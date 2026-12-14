#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Run the large GCC and LLVM execution corpora on native x86-64 Linux."""

import argparse
from collections import Counter
import os
from pathlib import Path
import platform
import resource
import shutil
import sys
import tempfile

import compiler_gcc
from compiler_sources import PINS, prepare
from reference_lld import linker_version, reference_lld
from script_support import positive_int, save_json
from upstream_testsuite import ROOT, identity, report, validate


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("--suite", action="append", choices=(*compiler_gcc.SUITES, "llvm"),
                        help="repeatable, default all")
    parser.add_argument("--bald", type=Path, default=ROOT / "target/release/bald")
    parser.add_argument("--case", default="*", help="glob on program paths")
    parser.add_argument("--jobs", type=positive_int, default=4)
    parser.add_argument("--timeout", type=positive_int, default=30, help="seconds per program execution")
    parser.add_argument("--mode", choices=("plain", "gc"), default="plain")
    parser.add_argument("--keep-passes", action="store_true", help="retain passing GCC build directories")
    parser.add_argument("--offline", action="store_true")
    parser.add_argument("--list", action="store_true")
    parser.add_argument("--expect", type=Path)
    parser.add_argument("--update", action="store_true")
    parser.add_argument("--report-only", action="store_true")
    args = parser.parse_args()
    validate(args, parser)
    if platform.machine() != "x86_64" or sys.platform != "linux":
        parser.error("requires Linux x86-64")
    args.suite = args.suite or [*compiler_gcc.SUITES, "llvm"]
    if "llvm" in args.suite:
        for tool in ("cmake", "ninja", "clang", "clang++", "lit"):
            if not shutil.which(tool):
                parser.error(f"LLVM suite requires {tool} on PATH, see scripts/README.md")
    tools = {}
    has_gcc = bool(set(args.suite) & set(compiler_gcc.SUITES))
    if not args.list or "llvm" in args.suite:
        tools["lld"] = Path(reference_lld("ld.lld"))
    if not args.list:
        if not args.bald.is_file() or not os.access(args.bald, os.X_OK):
            parser.error("build Bald or supply --bald PATH")
        tools["bald"] = args.bald.resolve()
        if has_gcc:
            bfd = shutil.which(os.environ.get("BALD_REFERENCE_GNU_LD") or "ld.bfd")
            if not bfd:
                parser.error("install GNU ld.bfd or set BALD_REFERENCE_GNU_LD")
            tools["bfd"] = Path(bfd).absolute()
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    os.environ.update(BALD_CACHE="0", LC_ALL="C")
    os.environ.setdefault("RAYON_NUM_THREADS", "1")
    root = args.work.resolve()
    root.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="run-", dir=root))
    print(f"Run directory: {work}", flush=True)
    metadata = {"linkers": {k: {**identity(v), "version": linker_version(v)} for k, v in tools.items()},
                "mode": args.mode, "case": args.case, "suites": args.suite, "revisions": {},
                "timeout": args.timeout, "jobs": args.jobs}
    baseline, candidate = {}, {}
    if has_gcc:
        metadata["revisions"]["gcc"] = PINS["gcc"][1]
        if not args.list:
            metadata["gcc"] = linker_version("gcc")
            metadata["g++"] = linker_version("g++")
        src = prepare(work, "gcc", args.offline)
        baseline, candidate = compiler_gcc.run_gcc(work, src, tools, args)
        if not args.list:
            save_json(work / "gcc-results.json", {"reference": baseline, "bald": candidate})
    if "llvm" in args.suite:
        import compiler_llvm
        metadata["revisions"]["llvm"] = PINS["llvm"][1]
        for tool in ("clang", "clang++", "cmake", "ninja", "lit"):
            metadata[tool] = linker_version(tool)
        src = prepare(work, "llvm", args.offline)
        before, after = compiler_llvm.run_llvm(work, src, tools, args)
        baseline.update(before)
        candidate.update(after)
    if args.list:
        return 0
    if not baseline:
        parser.error("no matching programs")
    missing = []
    for suite in dict.fromkeys(args.suite):
        rows = [k for k, v in baseline.items() if v["suite"] == suite]
        if (rows or args.case == "*") and not any(k in candidate for k in rows):
            missing.append(suite)
        print(suite, len(rows), dict(Counter(baseline[k]["status"] for k in rows)),
              "Bald", dict(Counter(candidate[k]["status"] for k in rows if k in candidate)))
    ports = sum("/gcc-c-torture/" in name for name in baseline)
    if ports:
        print(f"LLVM selection includes {ports} ports of GCC torture tests")
    if missing:
        save_json(work / "results.json", {"metadata": metadata, "reference": baseline, "bald": candidate})
        raise SystemExit("no reference passes for " + ", ".join(missing))
    return report(work, baseline, candidate, metadata, args)


if __name__ == "__main__":
    raise SystemExit(main())
