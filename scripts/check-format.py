#!/usr/bin/env python3
"""Check the formatting of the workspace and the manifests outside it.

CI's `cargo fmt --check` gives every target to one rustfmt process. This
splits the same targets over the processors, in a fraction of the time.
"""

import collections
import concurrent.futures
import json
import os
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
MANIFESTS = {
    "Cargo.toml": "cargo fmt --all",
    "fuzz/Cargo.toml": "cargo fmt --manifest-path fuzz/Cargo.toml",
    "third-party/rayon-core/Cargo.toml": "cargo fmt --manifest-path third-party/rayon-core/Cargo.toml",
}


def targets(manifest):
    """The root source files of a manifest's own packages, by edition."""
    command = ["cargo", "metadata", "--no-deps", "--format-version", "1", "--manifest-path", manifest]
    metadata = json.loads(subprocess.run(command, cwd=ROOT, stdout=subprocess.PIPE, check=True).stdout)
    editions = collections.defaultdict(set)
    for package in metadata["packages"]:
        for target in package["targets"]:
            editions[target["edition"]].add(target["src_path"])
    return editions


def check(job):
    manifest, edition, files = job
    command = ["rustfmt", "--check", "--edition", edition, *files]
    return manifest, subprocess.run(command, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)


def main():
    workers = os.cpu_count() or 1
    jobs = []
    for manifest in MANIFESTS:
        for edition, files in targets(manifest).items():
            files = sorted(files)
            jobs += [(manifest, edition, files[at : at + 200]) for at in range(0, len(files), 200)]
    unformatted = []
    with concurrent.futures.ThreadPoolExecutor(workers) as pool:
        for manifest, result in pool.map(check, jobs):
            if result.returncode:
                sys.stderr.write(result.stdout)
                if manifest not in unformatted:
                    unformatted.append(manifest)
    for manifest in unformatted:
        print(f"format: run `{MANIFESTS[manifest]}`", file=sys.stderr)
    if unformatted:
        return 1
    print("format: OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
