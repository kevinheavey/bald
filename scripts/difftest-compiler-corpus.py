#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Run pinned GCC compatibility and LLVM MultiSource programs on Linux x86-64.

Each case compiles once. Feed the same inputs to Bald and the pinned LLD,
then check both executions against the program's own success criteria.
See scripts/README.md for the matrix and replay instructions.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import fnmatch
import hashlib
import os
from pathlib import Path
import platform
import shlex
import shutil
import subprocess
import sys
import tempfile

from compiler_sources import PINS
from reference_lld import linker_version, reference_lld
from script_support import positive_int
from upstream_testsuite import ROOT, identity, linker_shim, report, run, validate

FIXTURES = ROOT / "scripts/fixtures/compiler-corpus"
MODES = ("plain", "gc", "archive-gc", "partial-gc", "icf", "incremental")
LLVM = {
    "city": ("Benchmarks/Prolangs-C++/city", "main.cpp"),
    "compiler": ("Benchmarks/Prolangs-C/compiler", "main.c"),
    "frame_layout": ("UnitTests/C++11/frame_layout", "frame_layout.cpp"),
    "hexxagon": ("Applications/hexxagon", "hexxagon.cpp"),
}


def manifest(suite):
    entries = {}
    for line in (FIXTURES / f"{suite}.sha256").read_text().splitlines():
        digest, name = line.split()
        entries[name] = digest
    return entries


def cases():
    result = {}
    for path in manifest("gcc"):
        if path.endswith("_main.C"):
            stem = path.removesuffix("_main.C")
            name = "gcc/" + stem.removeprefix("g++.dg/compat/")
            result[name] = [stem + suffix for suffix in ("_main.C", "_x.C", "_y.C")]
    llvm = manifest("llvm")
    for name, (folder, main) in LLVM.items():
        first = f"{folder}/{main}"
        result["llvm/" + name] = [first] + [
            p for p in llvm if p.startswith(folder + "/")
            and p.endswith((".c", ".cpp")) and p != first]
    return result


def prepare(suite, cache, destination, offline):
    repo, revision, folder = PINS[suite]
    base = f"https://raw.githubusercontent.com/{repo}/{revision}/{folder}"

    def stage(entry):
        name, digest = entry
        path = cache / suite / revision / name
        if not path.exists():
            if offline:
                raise SystemExit(f"missing offline input: {path}")
            data = subprocess.check_output(
                ["curl", "-fsSL", "--retry", "2", "--max-time", "45", f"{base}/{name}"])
        else:
            data = path.read_bytes()
        if hashlib.sha256(data).hexdigest() != digest:
            raise SystemExit(f"SHA-256 mismatch for {path}, remove the bad file and retry")
        if not path.exists():
            path.parent.mkdir(parents=True, exist_ok=True)
            with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as tmp:
                tmp.write(data)
            os.replace(tmp.name, path)
        # Exclude untracked files (including headers) in the reusable cache.
        target = destination / suite / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)

    with ThreadPoolExecutor(6) as pool:
        list(pool.map(stage, manifest(suite).items()))


def flags(name, source):
    # GCC can elide the replacement allocator calls that new1 checks at -O2.
    flags = ["-O0" if name == "gcc/eh/new1" else "-O2",
             "-fPIE", "-ffunction-sections", "-fdata-sections"]
    if name == "llvm/compiler":
        return flags + ["-std=gnu89", "-fcommon"]
    if name in ("gcc/abi/bitfield1", "gcc/abi/bitfield2"):
        sign = "unsigned" if name.endswith("1") else "signed"
        return flags + ["-ansi", "-pedantic-errors", f"-f{sign}-bitfields"]
    if name == "gcc/eh/unexpected1" and source.name.endswith(("_x.C", "_y.C")):
        return flags + ["-std=c++98"]
    if name == "gcc/abi/pr38736" and source.name.endswith("_y.C"):
        flags.append("-mavx")
    if name == "llvm/hexxagon":
        flags.append("-DSMALL_PROBLEM_SIZE")
    return flags + ["-std=c++11" if name == "llvm/frame_layout" else "-std=gnu++14"]


def command(directory, step, argv, *, input_file=None, timeout=90):
    with (directory / "commands.log").open("a") as stream:
        print(f"# {step}", file=stream)
        print(shlex.join(map(str, argv)), "<", shlex.quote(str(input_file or os.devnull)), file=stream)
    with open(input_file or os.devnull, "rb") as stdin:
        return run(argv, directory, directory / f"{step}.log", stdin=stdin, timeout=timeout)


def build(directory, name, sources, driver, modes):
    objects = []
    for source in sources:
        obj = directory / (source.stem + ".o")
        argv = [driver, *flags(name, source), "-I", source.parent, "-c", source, "-o", obj]
        if command(directory, source.name, argv):
            raise SystemExit(f"compile failed: {directory / source.name}.log")
        objects.append(obj)
    if "archive-gc" in modes:
        if command(directory, "ar", ["ar", "rcs", "parts.a", *reversed(objects[1:])]):
            raise SystemExit(f"archive failed: {directory / 'ar.log'}")
    if "incremental" in modes:
        # Equal-size edits with a visible effect even for otherwise silent programs.
        src = directory / "marker.c"
        src.write_text('#include <unistd.h>\n__attribute__((constructor)) '
                       'static void mark(void) { write(2, MARK, 1); }\n')
        for tag in ("A", "B"):
            argv = ["gcc", "-fPIE", f'-DMARK="{tag}"', "-c", src, "-o", f"{tag}.o"]
            if command(directory, tag, argv):
                raise SystemExit(f"marker compile failed: {directory / tag}.log")
    return objects


def check(directory, driver, linker, objects, mode, expected, stdin, bald):
    directory.mkdir(parents=True)
    trace = directory / "links.jsonl"
    shim = linker_shim(directory / "bin", linker, trace, driver="ld.lld")
    inputs = objects
    options = ["-pie"]
    if mode in ("gc", "archive-gc", "partial-gc", "icf"):
        options.append("-Wl,--gc-sections")
    if mode == "archive-gc":
        inputs = [objects[0], objects[0].parent / "parts.a"]
    if mode == "partial-gc":
        rc = command(directory, "partial", [shim, "-r", *objects, "-o", "combined.o"])
        if rc:
            return {"status": "PARTIAL_FAIL", "exit": rc}
        inputs = ["combined.o"]
    if mode == "icf":
        options.append("-Wl,--icf=safe")
    if mode == "incremental":
        inputs = [*objects, "marker.o"]
        if bald:
            options.append("-Wl,--incremental,--stats")
    result = {"status": "PASS"}
    for tag in (("A", "B") if mode == "incremental" else ("",)):
        if tag:
            shutil.copyfile(objects[0].parent / f"{tag}.o", directory / "marker.o")
        before = trace.stat().st_size if trace.exists() else 0
        rc = command(directory, "link" + tag,
                     [driver, f"-B{shim.parent}/", *options, *inputs, "-o", "app"])
        if not trace.exists() or trace.stat().st_size == before:
            raise SystemExit(f"driver did not invoke {shim}, see {directory}/link{tag}.log")
        if rc:
            return {"status": "LINK_FAIL", "step": tag, "exit": rc}
        if tag == "B" and bald:
            stats = (directory / "linkB.log").read_text(errors="replace")
            result["relink"] = [line for line in stats.splitlines()
                                if any(x in line for x in ("patch-link", "re-place", "declined", "null-link"))]
        try:
            rc = command(directory, "run" + tag, ["./app"], input_file=stdin, timeout=20)
        except OSError as error:
            return {"status": "EXEC_FAIL", "step": tag, "error": str(error)}
        if rc:
            return {"status": "RUN_FAIL", "step": tag, "exit": rc}
        if (directory / f"run{tag}.log").read_bytes() != tag.encode() + expected:
            return {"status": "OUTPUT_MISMATCH", "step": tag}
    return result


def exercise(work, name, paths, modes, linkers):
    directory = work / name
    directory.mkdir(parents=True)
    sources = [work / "src" / name.split("/")[0] / path for path in paths]
    driver = "gcc" if sources[0].suffix == ".c" else "g++"
    objects = build(directory, name, sources, driver, modes)
    expected, stdin = b"", None
    if name.startswith("llvm/"):
        folder = sources[0].parent
        output, = folder.glob("*.reference_output*")
        expected = output.read_bytes()
        if not expected.endswith(b"exit 0\n"):
            raise SystemExit(f"unexpected LLVM exit convention: {output}")
        expected = expected.removesuffix(b"exit 0\n")
        if name == "llvm/hexxagon":
            stdin = folder / "input"
    results = {}
    for mode in modes:
        key = f"{name}/{mode}"
        results[key] = [check(directory / mode / side, driver, linker, objects, mode,
                              expected, stdin, side == "bald") for side, linker in linkers.items()]
        statuses = [row["status"] for row in results[key]]
        if statuses != ["PASS", "PASS"]:
            print(key, *statuses, flush=True)
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path, help="cache and fresh run directories")
    parser.add_argument("--bald", type=Path, default=ROOT / "target/release/bald")
    parser.add_argument("--case", default="*", help="case glob, e.g. gcc/eh/* or llvm/city")
    parser.add_argument("--mode", choices=MODES, action="append", help="repeatable, default all")
    parser.add_argument("--jobs", type=positive_int, default=2)
    parser.add_argument("--offline", action="store_true", help="require cached sources")
    parser.add_argument("--list", action="store_true", help="list matching programs without downloading")
    parser.add_argument("--expect", type=Path)
    parser.add_argument("--update", action="store_true")
    parser.add_argument("--report-only", action="store_true")
    args = parser.parse_args()
    validate(args, parser)
    if not args.list and not (args.bald.is_file() and os.access(args.bald, os.X_OK)):
        parser.error(f"missing Bald executable: {args.bald} (build it or use --bald PATH)")
    selected = {k: v for k, v in cases().items() if fnmatch.fnmatchcase(k, args.case)}
    if not selected:
        parser.error("no matching programs")
    if args.list:
        print(*selected, sep="\n")
        return 0
    if sys.platform != "linux" or platform.machine() != "x86_64":
        parser.error("requires Linux x86-64")
    modes = list(dict.fromkeys(args.mode or MODES))
    skipped = []
    if "avx" not in Path("/proc/cpuinfo").read_text().split() and "gcc/abi/pr38736" in selected:
        skipped.append("gcc/abi/pr38736")
        del selected[skipped[0]]
        print("Skipping gcc/abi/pr38736 (AVX unavailable)")
    if not selected:
        parser.error("no runnable programs")
    # Each Bald output owns its cache. Never share a caller's cache between workers.
    os.environ.pop("BALD_CACHE", None)
    root = args.work.resolve()
    root.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="run-", dir=root))
    print(f"Run directory: {work}", flush=True)
    linkers = {"reference": Path(reference_lld("ld.lld")), "bald": args.bald.resolve()}
    suites = sorted({name.split("/")[0] for name in selected})
    metadata = {"revisions": {s: PINS[s][1] for s in suites}, "skipped": skipped, "modes": modes,
                "tools": {tool: linker_version(tool) for tool in ("gcc", "g++", "ar")},
                "linkers": {k: {**identity(v), "version": linker_version(v)} for k, v in linkers.items()}}
    for suite in suites:
        prepare(suite, root / "cache", work / "src", args.offline)
    baseline, candidate = {}, {}
    with ThreadPoolExecutor(args.jobs) as pool:
        tasks = [pool.submit(exercise, work, name, paths, modes, linkers)
                 for name, paths in selected.items()]
        for task in tasks:
            for key, (reference, bald) in task.result().items():
                baseline[key], candidate[key] = reference, bald
    if "incremental" in modes:
        patched = sum(any(line.startswith("bald: patch-link:") for line in r.get("relink", []))
                      for r in candidate.values())
        print(f"Bald reported patch-link for {patched}/{len(selected)} incremental cases")
    failed = any(r["status"] != "PASS" for r in baseline.values())
    if failed and args.update:
        raise SystemExit("refusing to update expectations after reference failures")
    status = report(work, baseline, candidate, metadata, args)
    return status or int(failed and not args.report_only)


if __name__ == "__main__":
    raise SystemExit(main())
