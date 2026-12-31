#!/usr/bin/env python3
"""Check the formatting of the workspace and the manifests outside it.

CI's `cargo fmt --check` gives every target to one rustfmt process. This
splits the same targets over the processors, in a fraction of the time.
"""

import collections
import concurrent.futures
import json
import math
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


def batches(files, workers):
    """Spread neighboring roots (especially module-heavy integration tests) across processes."""
    files = sorted(files)
    # Use one invocation per worker when possible. Bound argument bytes too,
    # since Cargo gives us absolute paths and checkout paths vary in length.
    count = min(workers, math.ceil(len(files) / 200))
    count = max(count, math.ceil(len(files) / 1000))
    for index in range(count):
        batch = []
        size = 0
        for path in files[index::count]:
            length = len(os.fsencode(path)) + 1
            if batch and size + length > 96 * 1024:
                yield batch
                batch = []
                size = 0
            batch.append(path)
            size += length
        yield batch


def main():
    # Leave room for the other checks running alongside rustfmt on integration batches.
    cpus = getattr(os, "process_cpu_count", os.cpu_count)() or 1
    workers = 8 if cpus >= 16 else min(cpus, 4)
    unformatted = []
    with concurrent.futures.ThreadPoolExecutor(workers) as pool:
        jobs = []
        for manifest, editions in zip(MANIFESTS, pool.map(targets, MANIFESTS)):
            for edition, files in editions.items():
                jobs.extend((manifest, edition, batch) for batch in batches(files, workers))
        for manifest, result in pool.map(check, jobs):
            if result.returncode:
                sys.stderr.write(result.stdout or f"format: rustfmt status {result.returncode} for {manifest}\n")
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
