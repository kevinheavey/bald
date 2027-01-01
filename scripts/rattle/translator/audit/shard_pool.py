"""Compare translated compression and its translated scheduler with the Cargo libraries."""
import argparse
from contextlib import contextmanager
import json
from pathlib import Path
import subprocess
import tempfile

import be64_cases
import be64_source
import elf32_source
from measure import digest
import shard_pool_release as pool
import shard_pool_source as source
import shard_release as release
import shards
from verified import WORKSPACE, tree_hash
import zstd_reader


def check_library(report, be64=False):
    projection = be64_source if be64 else source
    # Optional whole-library proof attempt for machines with enough RAM.
    # Report the actual Bazel status and diagnostics, distinct from the
    # dependency checks used by the differential client.
    _, labels, _ = pool.inputs(report)
    with tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="pool_theorem_") as dst:
        root = Path(dst)
        pool.stage(root, zstd_reader.project(projection.sources()[2]), labels)
        result = subprocess.run(["bazel", "build", "--keep_going", "--jobs=1", f"//{root.name}:checked_pool"],
                                cwd=WORKSPACE)
        return result.returncode


@contextmanager
def clients(report, be64=False, *, augment=None):
    projection = be64_source if be64 else source
    required, labels, helper = pool.inputs(report)
    directories = (release.CASE, elf32_source.CASE)
    extra = source.EXTRA
    if be64:
        directories += (be64_source.CASE,)
        extra = [*extra, "bald_input_be64"]
    before = {p: tree_hash(p) for p in directories}

    def sources():
        programs = projection.sources()
        if augment:
            programs = tuple(augment(p) for p in programs)
        cargo, direct, guest = programs
        return cargo, zstd_reader.project(direct), zstd_reader.project(guest)

    original, direct, guest = sources()
    with (tempfile.TemporaryDirectory() as tmp,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="pool_codec_") as dst):
        work, root = Path(tmp), Path(dst)
        encoder, args, objects = release.oracle(work / "oracle", required, extra)
        exe = pool.client(root, guest, labels, helper, be64)
        programs = pool.controls(work, args, objects, original, direct)
        programs["rattle_unproved"] = exe
        apps = {"encoder": encoder, **programs}
        hashes = {n: digest(f) for n, f in apps.items()}
        stamp = tree_hash(root)
        print("binaries", json.dumps(hashes, sort_keys=True), flush=True)
        yield work, programs, encoder
        if (hashes != {n: digest(f) for n, f in apps.items()} or tree_hash(root) != stamp
                or {p: tree_hash(p) for p in directories} != before
                or sources() != (original, direct, guest) or pool.inputs(report) != (required, labels, helper)):
            raise ValueError("changed inputs during compression comparison")


def run(report, benchmark=False, gdb=None, validator=None, be64=False):
    with clients(report, be64) as (work, programs, encoder):
        shards.exercise(work, programs, encoder, benchmark, gdb, True, validator, callbacks=False)
        if be64:
            be64_cases.exercise(work, programs, encoder, gdb)
    print("matched original Cargo, focused Rust and unproved translated pool twice", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path, help="release reach of the three compression roots")
    parser.add_argument("--bench", action="store_true", help="also compare one, two and four CPU throughput")
    parser.add_argument("--gdb", type=Path, help="trace worker overlap and codec paths with GNU GDB")
    parser.add_argument("--validator", type=Path, help="release probe for the validation client")
    parser.add_argument("--be64", action="store_true", help="also check big-endian ELF64 conversion and reads")
    parser.add_argument("--check-library", action="store_true",
                        help="only attempt the full theorem, propagating failures")
    args = parser.parse_args()
    if args.check_library:
        if args.bench or args.gdb or args.validator:
            parser.error("the library check has no runtime or benchmark")
        raise SystemExit(check_library(args.report.resolve(strict=True), args.be64))
    run(args.report.resolve(strict=True), args.bench, args.gdb, args.validator, args.be64)
