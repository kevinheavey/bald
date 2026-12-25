"""Cached dependency layers for corpus build jobs.

A job's dependencies used to be installed into a fresh root over the base
every time; most jobs reinstall the same packages. Here each job's
dependency install goes into its own overlay layer, which is kept and
offered to later jobs.

A layer is the upper directory of a dependency install, stacked on its
parent layers and the base. Its package set is every non-base package
installed below and in it: (cpv, sorted enabled USE, BUILD_TIME), the
build time telling apart binpkgs of the same version and USE. A job may
reuse a layer only when that set is a subset of the job's own planned
dependency set (resolve-deps.py in a fresh base root), so a job never sees
a package it would not have installed itself. Its install then adds the
rest, and run-builds.py checks the result equals the plan before building.

Layers hold no per-job configuration (/etc/portage/package.*), logs or
temporary files. Unused leaf layers are evicted, least recently used
first, above a size budget.
"""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import threading
import time
from pathlib import Path

MAX_DEPTH = 8
# Per-job state a layer must not pass on.
STRIP = ("etc/portage/package.use", "etc/portage/package.accept_keywords", "etc/portage/package.unmask",
         "etc/portage/package.license", "etc/portage/package.mask", "tmp", "var/tmp", "var/log", "run",
         "var/cache/edb", "corpus")

Key = tuple  # (cpv, use tuple, build_time)


def key_of(cpv: str, use, build_time: str) -> Key:
    return (cpv, tuple(sorted(use)), build_time)


def vdb_keys(root: Path, base_keys: set[Key]) -> set[Key]:
    """Packages installed in a merged root, less those identical to the base
    root's (same version, USE and build time): a base package reinstalled
    with other USE counts."""
    keys = set()
    vdb = root / "var/db/pkg"
    for cat in vdb.iterdir():
        for pkg in cat.iterdir():
            cpv = f"{cat.name}/{pkg.name}"

            def read(name: str) -> str:
                p = pkg / name
                return p.read_text().strip() if p.exists() else ""
            key = key_of(cpv, read("USE").split(), read("BUILD_TIME"))
            if key not in base_keys:
                keys.add(key)
    return keys


class Store:
    def __init__(self, top: Path, budget_bytes: int):
        self.top = top
        self.budget = budget_bytes
        self.lock = threading.Lock()
        (top / "layers").mkdir(parents=True, exist_ok=True)
        # Unfinished layers from an interrupted run.
        shutil.rmtree(top / "tmp", ignore_errors=True)
        (top / "tmp").mkdir()
        self.index_path = top / "index.json"
        self.layers: dict[str, dict] = {}
        if self.index_path.exists():
            for lid, meta in json.loads(self.index_path.read_text()).items():
                if (top / "layers" / lid / "fs").is_dir():
                    meta["keys"] = {tuple((k[0], tuple(k[1]), k[2])) for k in meta["keys"]}
                    meta["users"] = 0
                    self.layers[lid] = meta
        self.counter = int(time.time() * 1000)

    def _save(self) -> None:
        data = {lid: {**m, "keys": sorted([k[0], list(k[1]), k[2]] for k in m["keys"]), "users": 0}
                for lid, m in self.layers.items()}
        tmp = self.index_path.with_suffix(".tmp")
        tmp.write_text(json.dumps(data))
        tmp.replace(self.index_path)

    def chain(self, lid: str | None) -> list[str]:
        out = []
        while lid:
            out.append(lid)
            lid = self.layers[lid]["parent"]
        return out

    def fs(self, lid: str) -> Path:
        return self.top / "layers" / lid / "fs"

    def acquire(self, planned: set[Key]) -> list[str]:
        """The chain (top first) of the largest layer whose packages are all
        planned, marked in use; [] for none."""
        with self.lock:
            best = None
            for lid, meta in self.layers.items():
                if meta["depth"] < MAX_DEPTH and meta["keys"] <= planned:
                    if best is None or len(meta["keys"]) > len(self.layers[best]["keys"]):
                        best = lid
            chain = self.chain(best)
            for lid in chain:
                self.layers[lid]["users"] += 1
                self.layers[lid]["used"] = time.time()
            return chain

    def release(self, chain: list[str]) -> None:
        with self.lock:
            for lid in chain:
                if lid in self.layers:
                    self.layers[lid]["users"] -= 1

    def new_dir(self) -> Path:
        with self.lock:
            self.counter += 1
            d = self.top / "tmp" / f"L{self.counter}"
        (d / "fs").mkdir(parents=True)
        (d / "work").mkdir()
        return d

    def add(self, d: Path, parent_chain: list[str], keys: set[Key]) -> str | None:
        """Keep a finished dependency install as a layer (in use by the
        caller, who releases it with the rest of its chain)."""
        for rel in STRIP:
            p = d / "fs" / rel
            if p.is_dir() and not p.is_symlink():
                shutil.rmtree(p)
            elif p.exists() or p.is_symlink():
                p.unlink()
        shutil.rmtree(d / "work", ignore_errors=True)
        size = int(subprocess.run(["du", "-sxb", str(d / "fs")], capture_output=True, text=True)
                   .stdout.split()[0] or 0)
        parent = parent_chain[0] if parent_chain else None
        with self.lock:
            lid = d.name
            os.rename(d, self.top / "layers" / lid)
            self.layers[lid] = {"parent": parent, "depth": len(parent_chain) + 1, "keys": set(keys),
                                "size": size, "used": time.time(), "users": 1}
            self._evict()
            self._save()
        return lid

    def _evict(self) -> None:
        total = sum(m["size"] for m in self.layers.values())
        if total <= self.budget:
            return
        parents = {m["parent"] for m in self.layers.values()}
        for lid in sorted(self.layers, key=lambda lid: self.layers[lid]["used"]):
            if total <= self.budget:
                break
            meta = self.layers[lid]
            if meta["users"] or not meta["size"] or lid in parents:
                continue
            total -= meta["size"]
            del self.layers[lid]
            shutil.rmtree(self.top / "layers" / lid, ignore_errors=True)
            parents = {m["parent"] for m in self.layers.values()}

    def stats(self) -> dict:
        with self.lock:
            return {"layers": len(self.layers), "bytes": sum(m["size"] for m in self.layers.values())}
