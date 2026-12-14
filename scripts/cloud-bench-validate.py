"""Verify all compact cloud workloads and record traced input identities."""

import json
import os
from pathlib import Path
import subprocess
import sys

import bench_env
import bench_exec
import bench_host
import bench_manifest
import bench_rwargs

REPO = Path("/workspace/bald")
ROOT = Path("/workspace/bench-cloud")
BENCH = Path("/workspace/reference/bench")
LINKERS = {
    "bald": REPO / "target/release/bald",
    "wild": Path("/workspace/reference/wild/target/release/wild"),
    "mold": Path("/workspace/reference/mold/target/release/mold"),
}
OUT = ROOT / "outputs"


def synthetic(name, directory, objects, expected, extra=()):
    return dict(
        name=name,
        cwd=str(directory),
        args=[str(p) for p in objects] + list(extra),
        expected=expected,
        kind="generated",
    )


def objects(directory, pattern, count):
    paths = sorted(directory.glob(pattern))
    if len(paths) != count:
        raise RuntimeError(
            f"Expected {count} {pattern} in {directory}, found {len(paths)}"
        )
    return paths


def workloads():
    cases = []
    for n, code in [(9, 29), (61, 43), (201, 61)]:
        d = BENCH / f"mid{n}"
        cases.append(
            synthetic(
                f"chain-{n}",
                d,
                [d / f"s{i}.o" for i in range(n - 1)] + [d / "main.o"],
                code,
            )
        )
    d = BENCH / "w1"
    cases.append(
        synthetic("chain-2000", d, objects(d, "s*.o", 2000) + [d / "main.o"], 17)
    )
    for name, dirname, extra in [
        ("cpp-debug", "cpp-dbg", []),
        ("cpp-debug-gc", "fs", ["--gc-sections"]),
        ("cpp-release", "cpp-rel", []),
    ]:
        d = BENCH / dirname
        cases.append(
            synthetic(
                name, d, [d / "start.cpp.o"] + objects(d, "tu*.cpp.o", 300), 26, extra
            )
        )
    d = BENCH / "archive-density"
    for label in ["01", "25", "100"]:
        code = int((d / f"main{label}.expected").read_text())
        cases.append(
            synthetic(
                f"archive-{label}-percent",
                d,
                [d / f"main{label}.o", d / "libmembers.a"],
                code,
            )
        )
    d = BENCH / "custom-sections"
    cases.append(synthetic("custom-sections-12288", d, [d / "custom-sections.o"], 23))
    d = BENCH / "dso-rel"
    cases.append(
        synthetic(
            "shared-library-400",
            d,
            [d / "score.o"] + objects(d, "unit*.o", 400),
            int((d / "score.expected").read_text()),
            ["-shared"],
        )
    )
    cases[-1]["kind"] = "shared-library"
    for mode in ["debug", "release"]:
        capture = ROOT / f"ripgrep-{mode}-capture.txt"
        rw = capture.read_text().strip()
        args = bench_rwargs.argv(rw, [], "__OUTPUT__")[:-2]
        cases.append(
            dict(
                name=f"ripgrep-{mode}",
                cwd=str(ROOT),
                args=args,
                expected="version",
                kind="real-application",
                capture=rw,
            )
        )
    return cases


def link_command(case, arm, threads, output):
    entry = (
        []
        if case["kind"] in ["real-application", "shared-library"]
        else ["-e", "_start"]
    )
    return [
        str(LINKERS[arm]),
        "--no-fork",
        f"--threads={threads}",
        *entry,
        *case["args"],
        "-o",
        str(output),
    ]


def verify(case, path, environment):
    if case["kind"] == "shared-library":
        code = (
            "import ctypes,sys; lib=ctypes.CDLL(sys.argv[1]); "
            "lib.score.restype=ctypes.c_uint; "
            "sys.exit(0 if lib.score()==int(sys.argv[2]) else 1)"
        )
        return (
            subprocess.run(
                [sys.executable, "-c", code, str(path), str(case["expected"])],
                env=environment,
                capture_output=True,
            ).returncode
            == 0
        )
    if case["kind"] == "real-application":
        version = subprocess.run(
            [str(path), "--version"], env=environment, capture_output=True
        )
        search = subprocess.run(
            [str(path), "-n", "marker", str(ROOT / "search-fixture.txt")],
            env=environment,
            capture_output=True,
        )
        return (
            version.returncode == 0
            and b"ripgrep 15.1.0" in version.stdout
            and (search.returncode == 0 and search.stdout == b"2:cloud marker\n")
        )
    return bench_exec.verify_output(str(path), case["expected"], environment)


def main():
    OUT.mkdir(exist_ok=True)
    (ROOT / "traces").mkdir(exist_ok=True)
    os.sched_setaffinity(0, sorted(os.sched_getaffinity(0))[:4])
    environment = bench_env.cold_link_environment()
    bench_host.assert_no_compilers()
    bench_host.assert_output_space(OUT)
    (ROOT / "search-fixture.txt").write_text("plain\ncloud marker\nlast\n")
    cases = workloads()
    if len(cases) != 14 or len(os.sched_getaffinity(0)) < 4:
        raise RuntimeError("Expected 14 workloads and four allowed CPUs")
    checks = []
    inputs = set()
    for case in cases:
        for arm in LINKERS:
            for threads in (1, 4):
                output = OUT / f"readiness-{case['name']}-{arm}-t{threads}"
                command = link_command(case, arm, threads, output)
                if threads == 4:
                    trace = ROOT / "traces" / f"readiness-{case['name']}-{arm}.strace"
                    rc, error, opened = bench_manifest.trace_command_inputs(
                        command,
                        cwd=Path(case["cwd"]),
                        environment=environment,
                        trace=trace,
                        excluded=[output, trace],
                    )
                    if not opened:
                        raise RuntimeError(f"No inputs traced for {trace}")
                    inputs.update(opened)
                else:
                    _, rc, drained, error = bench_exec.run(
                        command, cwd=case["cwd"], environment=environment
                    )
                    if not drained:
                        raise RuntimeError(f"Undrained descendants: {error}")
                if rc or not verify(case, output, environment):
                    raise RuntimeError(
                        f"Failed {case['name']}/{arm}/t{threads}: rc={rc} {error}"
                    )
                checks.append(
                    dict(case=case["name"], arm=arm, threads=threads, passed=True)
                )
                bench_exec.remove_output(str(output))
        print("Verified:", case["name"], flush=True)
    linkers = {}
    for arm, binary in LINKERS.items():
        source = REPO if arm == "bald" else Path("/workspace/reference") / arm
        linkers[arm] = dict(
            path=str(binary),
            sha256=bench_manifest.sha256(binary),
            revision=subprocess.check_output(
                ["git", "-C", str(source), "rev-parse", "HEAD"], text=True
            ).strip(),
            version=subprocess.check_output(
                [str(binary), "--version"], text=True, env=environment
            ).strip(),
        )
    report = dict(
        name="bald-cloud-bench",
        status="passed",
        published=False,
        checks=checks,
        linkers=linkers,
        inputs=bench_manifest.file_identities(inputs),
        host=bench_manifest.linux_host_controls(),
        scope="Compact synthetic corpus and ripgrep debug/release; functional and tracing readiness, no performance qualification",
    )
    (ROOT / "readiness.json").write_text(json.dumps(report, indent=2) + "\n")
    print(
        f"{len(checks)} functional link checks passed; {len(inputs)} traced input files"
    )


if __name__ == "__main__":
    main()
