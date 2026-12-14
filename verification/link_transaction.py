#!/usr/bin/env python3
"""Fail ELF invocations after the backend returns, then relink twice."""

import argparse
from contextlib import nullcontext
from pathlib import Path
import re
import struct
import tempfile

from link_history import History, audit, provider, require


def keys(work):
    data = (work / "cache").read_bytes()
    require(data[:8] == b"BALDHCF\0", "cache missing after failed completion")
    return tuple(struct.unpack_from("<Q", data, i)[0] for i in (32, 112))


def trial(root, linker, route, busy=False):
    work = root / ("busy" if busy else route)
    h = History(work, linker, None)
    args = ["left.o", "--dependency-file=dep.d"]
    dep = work / "dep.d"

    def link(expected, fail=False):
        result = h.invoke(args, True)
        if fail:
            require(result.returncode > 0 and "writing --dependency-file dep.d" in result.stderr,
                    f"expected a late dependency failure: {result}")
        else:
            require(result.returncode == 0 and b"left.o" in dep.read_bytes(), f"link failed: {result}")
        fast = re.findall(r"bald: (null|patch|replace)-link:", result.stderr)
        if expected == "full":
            require(not fast and re.search(r"bald:\s+write:", result.stderr), result.stderr)
        else:
            require(fast == [expected], f"expected {expected}: {result.stderr}")

    provider(work, "left", "strong", 5)
    link("full")
    audit(h.out, 5)
    before = h.out.read_bytes()
    initial = keys(work)
    require(all(initial), "seed missing a command key")
    value = 5 if route == "null" else 9
    padding = 256 if route == "replace" else 0
    provider(work, "left", "strong", value, padding)
    if route == "full":
        args.append("--gc-sections")

    dep.unlink()
    dep.mkdir()
    # A reader prevents reusing the previous inode. With no reader on
    # tmpfs the in-place patch and full write can consume the old output.
    with h.out.open("rb") if busy else nullcontext():
        link(route, fail=True)
    if busy or route == "null":
        require(h.out.read_bytes() == before, f"{route}: lost an untouched predecessor")
    else:
        require(not h.out.exists(), f"{route}: expected withdrawal of the reused output")
    require(keys(work) == (initial if route == "full" else (0, 0)), f"{route}: wrong command keys")

    dep.rmdir()
    link("full")
    require(all(keys(work)), "repair did not publish both keys")
    repaired = audit(h.out, value, gc=route == "full")
    recovered = h.out.read_bytes()
    fresh = h.invoke(args, False)
    require(fresh.returncode == 0, fresh.stderr)
    reference = audit(work / "fresh", value, gc=route == "full")
    require(repaired.observations == reference.observations, "recovery disagrees with a fresh executable")
    # Same layout flags, separate output directory with an empty cache.
    cold = History(work / "cold", linker, None)
    provider(cold.work, "left", "strong", value, padding)
    run = cold.invoke(args, True)
    require(run.returncode == 0 and re.search(r"bald:\s+write:", run.stderr), run.stderr)
    require(recovered == cold.out.read_bytes(), "recovery differs from a cold incremental image")
    link("null")
    require(h.out.read_bytes() == recovered, "null hit changed the recovered executable")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    args = parser.parse_args()
    linker = args.linker.resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="link-transaction-") as root:
        for route in ("null", "patch", "replace", "full"):
            trial(Path(root), linker, route)
        trial(Path(root), linker, "full", busy=True)
    print("Checked 5 late failures, 2 preserved outputs, 3 withdrawals and 5 full/null recoveries")


if __name__ == "__main__":
    main()
