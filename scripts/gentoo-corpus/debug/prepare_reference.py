#!/usr/bin/env python3
"""Fetch the pinned review template, release indexes and a small end-to-end example."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import tempfile

import inventory
import review_metadata
from restore_worker import PARTS, REVISION, verify
from validate import PINS


def prepare(root):
    hub = f"{inventory.HUB}/datasets/{inventory.DATASET}"

    def get(job):
        url, path, digest = job
        path.parent.mkdir(parents=True, exist_ok=True)
        if not path.exists():
            with tempfile.TemporaryDirectory(dir=path.parent) as tmp:
                temp = Path(tmp) / "download"
                inventory.download(url, temp)
                verify(temp, digest)
                temp.replace(path)
        verify(path, digest)

    jobs = []
    for name in ("packages.parquet", "objects.parquet", "invocations.parquet", "src/sources.parquet"):
        suffix, rev = ("-sources", PINS["sources"]) if name.startswith("src/") else ("", PINS["release"])
        url = f"{hub}{suffix}/resolve/{rev}/{Path(name).name}"
        jobs.append((url, root / "release" / name, PINS["release_files"][name]))
    for folder, rev, part, digest in [
        ("template", review_metadata.REVISION, "recovery-20261229-b/w001/part-01", review_metadata.TEMPLATE_SUMS),
        ("example", REVISION, *PARTS["recovery"]),
    ]:
        prefix = f"{hub}/resolve/{rev}/gentoo-debug/{part}"
        manifest = root / folder / "SHA256SUMS"
        get((prefix + "/SHA256SUMS", manifest, digest))
        for line in manifest.read_text().splitlines():
            sha, name = line.split("  ", 1)
            if folder == "template" and not (name.startswith(("build/", "tools/")) or name in (
                    "recipes.json", "base-recipes.json", "provenance.json", "root-symlinks.json")):
                continue
            jobs.append((f"{prefix}/{name}", root / folder / name, sha))
    with ThreadPoolExecutor(max_workers=5) as pool:
        list(pool.map(get, jobs))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    prepare(parser.parse_args().work)
