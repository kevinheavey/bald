#!/usr/bin/env python3
# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow"]
# ///
"""Stage exact Gentoo release sources without evaluating recipes. See sources.md."""

import argparse
import hashlib
import json
import re
import shutil
import tempfile
from collections import defaultdict
from http.client import HTTPException
from pathlib import Path
from urllib.error import HTTPError
from urllib.parse import quote
from urllib.request import urlopen

import pyarrow as pa
import pyarrow.parquet as pq

REV = "d816a027f196fc4fa25e17e3fa50815deac0e394"
BASE = f"https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/resolve/{REV}/"
SUMS = "4a59b7efeca172f5aa8ed7882ae812cd8c213084ab82fc4decba748fa8b1e7f3"
SOURCE_SCHEMA = pa.schema([
    ("cpv", pa.string()), ("file", pa.string()), ("url", pa.string()),
    ("sha256", pa.string()), ("size", pa.int64()), ("license", pa.string()),
])


class Restricted(ValueError):
    pass


def verify(path, digest, size, name):
    if size is not None and path.stat().st_size != size:
        raise ValueError(f"size mismatch for {name}")
    with path.open("rb") as stream:
        if hashlib.file_digest(stream, "sha256").hexdigest() != digest:
            raise ValueError(f"SHA-256 mismatch for {name}")


class Release:
    def __init__(self, cache, offline):
        self.root = cache / REV
        self.offline = offline
        self.hashes = {"SHA256SUMS": SUMS}
        self.recipe_files = defaultdict(list)
        for line in self.get("SHA256SUMS").read_text().splitlines():
            digest, name = line.split("  ", 1)
            self.hashes[name] = digest
            parts = name.split("/")
            if parts[0] == "gentoo" and len(parts) >= 4:
                if parts[3] in ("Manifest", "metadata.xml", "files"):
                    self.recipe_files["/".join(parts[:3])].append(name)

        self.configs = defaultdict(list)
        for row in self.rows("configurations.parquet"):
            self.configs[row["cpv"]].append(row)
        self.sources = {}
        for row in self.rows("sources.parquet"):
            key = row["cpv"], row["file"]
            if key in self.sources:
                raise ValueError(f"duplicate source record {key}")
            self.sources[key] = row

    def rows(self, name):
        return pq.ParquetFile(self.get(name)).read().to_pylist()

    def get(self, name, digest=None, size=None):
        expected = self.hashes.get(name)
        if not expected or (digest is not None and expected != digest):
            raise ValueError(f"missing or inconsistent SHA256SUMS entry for {name}")
        path = self.root / name
        if path.exists():
            verify(path, expected, size, name)
            return path
        if self.offline:
            raise ValueError(f"offline cache miss for {name}")
        path.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=path.parent) as tmp:
            part = Path(tmp) / "download"
            try:
                with urlopen(BASE + quote(name), timeout=60) as src, part.open("wb") as dst:
                    shutil.copyfileobj(src, dst)
            except HTTPError as exc:
                error = Restricted if exc.code in (401, 403, 451) else ValueError
                raise error(f"HTTP {exc.code} for {name}") from exc
            verify(part, expected, size, name)
            part.replace(path)
        return path

    def stage(self, cpv, use, dest):
        configs = self.configs.get(cpv)
        if not configs:
            raise ValueError("no exact CPV in configurations.parquet")
        if use is not None:
            configs = [r for r in configs if set(r["use"].split()) == set(use.split())]
            if not configs:
                raise ValueError("no exact USE configuration")
        ebuilds = {(r["ebuild"], r["ebuild_sha256"]) for r in configs}
        if len(ebuilds) != 1:
            raise ValueError("conflicting ebuild records")
        ebuild, digest = ebuilds.pop()
        category, pf = cpv.split("/")
        directory = str(Path(ebuild).parent)
        if Path(directory).parent != Path("gentoo") / category or Path(ebuild).name != pf + ".ebuild":
            raise ValueError("ebuild path does not match CPV")
        recipe = self.get(ebuild, digest)
        # Static screen only. Never source shell code to resolve conditional flags.
        assignments = r"""(?m)^[ \t]*(?:export\s+)?RESTRICT\+?=("[^"]*"|'[^']*'|[^\n]*)"""
        for value in re.findall(assignments, recipe.read_text().replace("\\\n", "")):
            restriction = re.search(r"\b(fetch|mirror|bindist)\b", value)
            if restriction:
                raise Restricted(f"potential RESTRICT={restriction[0]} in {ebuild}")

        files = {}
        extras = self.recipe_files[directory]
        if directory + "/Manifest" not in extras:
            raise ValueError(f"missing Manifest for {directory}")
        for name in [ebuild, *extras]:
            relative = name.removeprefix("gentoo/")
            target = dest / "tree" / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(recipe if name == ebuild else self.get(name), target)
            files[relative] = self.hashes[name]

        archives = []
        dist = dest / "build/distfiles"
        dist.mkdir(parents=True)
        for name in sorted({f for r in configs for f in r["files"]}):
            row = self.sources.get((cpv, name))
            if not row:
                raise ValueError(f"no sources.parquet record for {cpv} and {name}")
            target = dist / Path(name).name
            if target.exists():
                raise ValueError(f"duplicate distfile basename for {name}")
            shutil.copyfile(self.get(name, row["sha256"], row["size"]), target)
            archives.append({**row, "file": target.name, "url": BASE + quote(name)})
        pq.write_table(pa.Table.from_pylist(archives, schema=SOURCE_SCHEMA), dest / "sources.parquet")
        record = dict(cpv=cpv, revision=REV, configurations=configs, files=files, archives=archives)
        (dest / "recipe.json").write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")
        return len(configs), len(archives)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path, help="new directory")
    parser.add_argument("--offline", action="store_true")
    parser.add_argument("--use", help="exact enabled USE set for one CPV (default all configurations)")
    parser.add_argument("cpv", nargs="+", help="exact category/package-version")
    args = parser.parse_args(argv)
    if args.use is not None and len(args.cpv) != 1:
        parser.error("--use requires one CPV")
    if args.out.exists():
        parser.error("--out must be new")
    args.out.mkdir(parents=True)
    errors = (ValueError, OSError, HTTPException, KeyError)
    requests = dict.fromkeys(args.cpv)
    try:
        release = Release(args.cache, args.offline)
    except errors as exc:
        results = [failure(cpv, exc) for cpv in requests]
    else:
        results = []
        for cpv in requests:
            try:
                dest = args.out / cpv
                with tempfile.TemporaryDirectory(dir=args.out) as tmp:
                    stage = Path(tmp) / "stage"
                    configs, archives = release.stage(cpv, args.use, stage)
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    stage.rename(dest)
                row = dict(cpv=cpv, revision=REV, status="staged",
                           configurations=configs, archives=archives)
            except errors as exc:
                row = failure(cpv, exc)
            results.append(row)
    for row in results:
        print(json.dumps(row), flush=True)
    (args.out / "report.json").write_text(json.dumps(results, indent=2) + "\n")
    return int(any(r["status"] != "staged" for r in results))


def failure(cpv, exc):
    status = "restricted" if isinstance(exc, Restricted) else "unavailable"
    return dict(cpv=cpv, revision=REV, status=status, reason=str(exc))


if __name__ == "__main__":
    raise SystemExit(main())
