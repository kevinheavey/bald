"""Native llvm-test-suite build, LLD execution and exact object replay."""

from concurrent.futures import ThreadPoolExecutor
import fnmatch
import json
from pathlib import Path
import sys

from upstream_testsuite import run


def configure(work, root, tools, args):
    build = work / "build"
    launcher = f"{sys.executable};{Path(__file__).with_name('compiler_llvm_link.py')};{tools['lld']}"
    command = ["cmake", "-G", "Ninja", "-S", root, "-B", build,
               "-DCMAKE_C_COMPILER=clang", "-DCMAKE_CXX_COMPILER=clang++",
               "-DCMAKE_BUILD_TYPE=Release", "-DTEST_SUITE_SUBDIRS=SingleSource;MultiSource",
               "-DTEST_SUITE_RUN_TYPE=train", "-DTEST_SUITE_BENCHMARKING_ONLY=OFF",
               "-DTEST_SUITE_COLLECT_CODE_SIZE=OFF", "-DTEST_SUITE_COLLECT_COMPILE_TIME=OFF",
               "-DTEST_SUITE_PROFILE_USE=OFF"]
    for lang in ("C", "CXX"):
        command += [f"-DCMAKE_{lang}_LINKER_LAUNCHER={launcher}", f"-DCMAKE_{lang}_FLAGS_RELEASE=-O1"]
    if args.mode == "gc":
        command += ["-DTEST_SUITE_EXTRA_C_FLAGS=-ffunction-sections -fdata-sections",
                    "-DTEST_SUITE_EXTRA_CXX_FLAGS=-ffunction-sections -fdata-sections",
                    "-DTEST_SUITE_EXTRA_EXE_LINKER_FLAGS=-Wl,--gc-sections"]
    if run(command, work, work / "configure.log"):
        raise SystemExit(f"LLVM configuration failed, see {work}/configure.log")
    return build


def selection(build, pattern):
    return sorted(str(test.relative_to(build))[:-5] for suite in ("SingleSource", "MultiSource")
                  for test in (build / suite).rglob("*.test")
                  if fnmatch.fnmatchcase(str(test.relative_to(build))[:-5], pattern))


def lit(build, names, side, args):
    if not names:
        return {}
    dest = build.parent / f"{side}-lit.json"
    argv = ["lit", "-j", args.jobs, "--timeout", args.timeout, "-o", dest,
            *(name + ".test" for name in names)]
    print(f"Running {len(names)} lit tests, see {dest.with_suffix('.log')}", flush=True)
    rc = run(argv, build, dest.with_suffix(".log"), timeout=14400)
    if rc not in (0, 1) or not dest.is_file():
        raise SystemExit(f"lit exited {rc}, see {dest.with_suffix('.log')}")
    results = {}
    for row in json.loads(dest.read_text())["tests"]:
        # A multi-run benchmark can also report one metric per RUN line.
        if row["name"].endswith(".test"):
            name = row["name"].split(" :: ", 1)[-1].removesuffix(".test")
            results[name] = {"status": row["code"], "suite": "llvm"}
    if set(results) != set(names):
        raise SystemExit(f"lit selection mismatch, see {dest}")
    return results


def replay(build, name, bald):
    app = build / name
    record = json.loads(Path(str(app) + ".link.json").read_text())
    argv = record["args"]
    if Path(record["cwd"]) / argv[argv.index("-o") + 1] != app:
        raise SystemExit(f"unexpected CMake link output for {name}")
    # No stale reference program can satisfy the second lit invocation.
    app.rename(str(app) + ".reference")
    cmd = [record["driver"], f"--ld-path={bald}", "-Wl,--no-fork,--threads=1", *argv]
    rc = run(cmd, record["cwd"], str(app) + ".bald.log", timeout=120)
    if rc or not app.is_file():
        return {"status": "LINK_FAIL", "exit": rc}
    return None


def compare(build, names, tools, args):
    eligible, baseline, candidate = [], {}, {}
    for name in names:
        app = build / name
        if app.is_file() and Path(str(app) + ".link.json").is_file():
            eligible.append(name)
        else:
            baseline[name] = {"status": "BUILD_FAIL", "suite": "llvm"}
    print(f"LLVM reference build: {len(eligible)}/{len(names)} executables", flush=True)
    baseline.update(lit(build, eligible, "reference", args))
    passing = [name for name in eligible if baseline[name]["status"] == "PASS"]
    print(f"LLVM replay: {len(passing)} reference passes", flush=True)
    alias = build.parent / "bin-llvm" / "ld.lld"
    alias.parent.mkdir()
    alias.symlink_to(tools["bald"])
    with ThreadPoolExecutor(args.jobs) as pool:
        tasks = {n: pool.submit(replay, build, n, alias) for n in passing}
        for name, task in tasks.items():
            failure = task.result()
            if failure:
                candidate[name] = failure
    candidate.update(lit(build, [n for n in passing if n not in candidate], "bald", args))
    return baseline, candidate


def run_llvm(work, root, tools, args):
    build = configure(work, root, tools, args)
    names = selection(build, args.case)
    if args.list:
        print(*names, sep="\n")
        return {}, {}
    if not names:
        return {}, {}
    print(f"LLVM selection: {len(names)} programs, build log: {work / 'ninja.log'}", flush=True)
    # Keep independent targets after compiler failures. Missing outputs are
    # recorded individually and never treated as Bald failures.
    rc = run(["ninja", "-j", args.jobs, "-k", "0", *names], build,
             work / "ninja.log", timeout=14400)
    if rc not in (0, 1):
        raise SystemExit(f"ninja exited {rc}, see {work}/ninja.log")
    return compare(build, names, tools, args)
