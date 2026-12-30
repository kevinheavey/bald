#!/usr/bin/env python3
"""Materialize a published build directory and its small inputs, without running it."""

import argparse
import hashlib
from pathlib import Path
import shutil
import tempfile

import inventory

REVISION = "2cf700850e0605ffdb6b6132b232f3a59a8f7925"
WORKERS = Path(__file__).resolve().parent / "workers"
# Independent SHA-256 pins of the three SHA256SUMS files.
PARTS = {
    "wave": ("wave-20261228-c/g03", "a97a1138ad27da46e280bd43738d7691662292a0bc0bd6e7110ac25e306c84d5"),
    "ghc": ("recovery-20261229-b/w010/part-01", "f35f826b051cfc0604875ff977f5823bd94bcbffaa0534e2809a3f16b6562d6a"),
    "recovery": ("recovery-20261230/w001/part-01", "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"),
}


def verify(path, expected):
    with path.open("rb") as stream:
        if hashlib.file_digest(stream, "sha256").hexdigest() != expected:
            raise ValueError(f"checksum mismatch for {path}")


def restore(worker, out, download=inventory.download):
    part, digest = PARTS[worker]
    url = f"{inventory.HUB}/datasets/{inventory.DATASET}/resolve/{REVISION}/gentoo-debug/{part}"
    if out.exists():
        raise FileExistsError(out)
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        root = Path(tmp)
        manifest = root / "SHA256SUMS"
        download(url + "/SHA256SUMS", manifest)
        verify(manifest, digest)
        sums = dict(line.split("  ", 1)[::-1] for line in manifest.read_text().splitlines())
        files = {"README.md", "packages.parquet", "sources.parquet", "recipes.json", "provenance.json"}
        if worker == "wave":
            files.update(("dependencies.json", "build-dependencies.json", "tools/fetch-case.py", "tools/LICENSE"))
        files.update(name for name in sums if name.startswith("build/"))
        for name in sorted(files):
            path = root / name
            path.parent.mkdir(exist_ok=True)
            if name.startswith("build/"):
                source = WORKERS / worker / path.name
                if not source.exists():
                    source = WORKERS / "common" / path.name
                shutil.copyfile(source, path)
            else:
                download(f"{url}/{name}", path)
            verify(path, sums[name])
        root.rename(out)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("worker", choices=PARTS)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    restore(args.worker, args.out)
