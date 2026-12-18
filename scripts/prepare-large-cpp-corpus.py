#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
# /// script
# requires-python = ">=3.12"
# dependencies = ["zstandard==0.23.0"]
# ///
"""Verify and extract the pinned large-C++ corpus outside the repository.

With --download and no archive at --archive, each requested Mold README
workload published in bald-artifacts (scripts/artifacts.json, release
mold-readme-linux-x64) is fetched on its own; any other comes from the
Zenodo archive, which is then downloaded whole. Either way every file of
the requested workloads must match the pinned inventory.
"""

import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import shutil
import tarfile
import urllib.request

import artifacts
from large_cpp_corpus import (
    ARCHIVE_BYTES,
    ARCHIVE_MD5,
    ARCHIVE_URL,
    MOLD_WORKLOADS,
    SUITES,
    inventory_name,
    manifest_path,
    verify_inventory,
)

MIRROR = artifacts.release_tag("mold-readme", "linux-x64")


def mirrored(suite, workloads):
    """The requested workloads that bald-artifacts publishes."""
    if suite != "mold-readme":
        return ()
    index = json.loads(artifacts.INDEX.read_text(encoding="utf-8")).get(MIRROR, {})
    return tuple(workload for workload in workloads if workload in index)


def fetch(workload, root):
    artifacts.fetch(argparse.Namespace(
        name=workload, kind="mold-readme", platform="linux-x64", root=root,
        source=None, recipe=None, key=None, allow_host_differences=False))


def verify_archive(archive_path, download):
    if not archive_path.exists() and download:
        archive_path.parent.mkdir(parents=True, exist_ok=True)
        temporary = archive_path.with_suffix(".download")
        urllib.request.urlretrieve(ARCHIVE_URL, temporary)
        temporary.rename(archive_path)
    with archive_path.open("rb") as source:
        digest = hashlib.file_digest(source, "md5").hexdigest()
    if digest != ARCHIVE_MD5 or archive_path.stat().st_size != ARCHIVE_BYTES:
        raise RuntimeError("archive size/checksum does not match pinned Zenodo input")


def extract(archive_path, root, workloads):
    print(f"Archive verified; extracting {len(workloads)} workloads", flush=True)
    with tarfile.open(archive_path, "r|gz") as archive:
        for member in archive:
            parts = PurePosixPath(member.name).parts
            if len(parts) > 1 and parts[0] == "bench" and parts[1] in workloads:
                archive.extract(member, root.parent, filter="data")


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--archive", type=Path, required=True)
    parser.add_argument("--destination", type=Path, required=True)
    parser.add_argument(
        "--download", action="store_true",
        help="fetch what is absent: published workloads alone, else the archive"
    )
    parser.add_argument("--suite", choices=SUITES, default="mold-readme")
    parser.add_argument("--workload", action="append", choices=MOLD_WORKLOADS,
                        help="prepare only this workload (repeatable; default: the whole suite)")
    args = parser.parse_args()
    workloads = tuple(args.workload or SUITES[args.suite])
    if not set(workloads) <= set(SUITES[args.suite]):
        parser.error(f"--workload must name workloads of the {args.suite} suite")
    published = mirrored(args.suite, workloads) if args.download and not args.archive.exists() else ()
    rest = tuple(workload for workload in workloads if workload not in published)
    if rest:
        verify_archive(args.archive, args.download)
    if args.destination.exists() and any(args.destination.iterdir()):
        raise RuntimeError(
            "destination must be empty to prevent mixing corpus versions"
        )
    root = args.destination / "bench"
    root.mkdir(parents=True, exist_ok=True)
    for workload in published:
        fetch(workload, root)
    if rest:
        extract(args.archive, root, rest)
    # The pinned inventory itself; verification hashes the requested workloads' files.
    shutil.copyfile(manifest_path(args.suite), root / inventory_name(args.suite))
    verify_inventory(root, args.suite, workloads)
    print(f"Prepared {len(workloads)} workloads ({len(published)} from {MIRROR})", flush=True)


if __name__ == "__main__":
    main()
