#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Mach-O scorecard: replay the published application links with Bald, Apple
ld and ld64.lld, and print the table in clanker-docs/BENCHMARKS.md#mach-o.

Each capture (see scripts/capture-macho-link.py) is fetched from
bald-artifacts when it is not under --root. Every linker's output is run
through a smoke check for its program, before and after timing, and must
give the same answer as the other linkers'. Rounds rotate the linker order;
each sample removes the output first and runs with Bald's cache and
incremental layout off. Ratios divide the other linker's median by Bald's,
with 95% paired bootstrap intervals.

    scripts/bench-macho-captures.py --bald target/release/bald [--rounds 11] [CASE ...]

With no CASE, the scorecard rows run. --rounds 0 only links and checks.
"""
from __future__ import annotations

import argparse
import json
import math
import random
import shutil
import statistics
import subprocess
import sys
import tempfile
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPTS))
import bench_env  # noqa: E402
import bench_exec  # noqa: E402

# Scorecard rows, in table order: capture name -> label.
SCORECARD = {
    "clang-21": "clang 21",
    "lld": "lld 21",
    "opt": "opt 21",
    "libLLVM.dylib": "libLLVM.dylib 21",
    "swift-format": "swift-format, release (SwiftPM)",
    "ruff-debug": "ruff, debug",
    "ruff-release": "ruff, release (ThinLTO)",
    "typst-debug": "typst, debug",
    "typst-release": "typst, release (ThinLTO)",
    "ra-debug": "rust-analyzer, debug",
    "ra-release": "rust-analyzer, release",
    "rg-debug": "ripgrep, debug",
    "rg-release": "ripgrep, release",
}
# Published but not in the table.
EXTRA = {
    "clang-tblgen": "clang-tblgen 21",
    "llvm-tblgen": "llvm-tblgen 21",
    "bald-1.0.0-debug": "Bald 1.0.0, debug",
}
# The LLVM links were captured at -O3; the scorecard links them at -O2.
LLVM = {"clang-21", "lld", "opt", "libLLVM.dylib", "clang-tblgen", "llvm-tblgen"}


def read_args(path: Path, llvm: bool) -> list[str]:
    args = path.read_text().splitlines()
    return ["-O2" if llvm and arg == "-O3" else arg for arg in args]


def ratio(a: list[float], b: list[float], seed: int = 410) -> tuple[float, float, float]:
    """median(a) / median(b), with a 95% interval from paired resampling of rounds."""
    randomizer = random.Random(seed)
    indices = range(len(a))

    def resample() -> float:
        picks = randomizer.choices(indices, k=len(a))
        return statistics.median(a[i] for i in picks) / statistics.median(b[i] for i in picks)

    estimates = sorted(resample() for _ in range(10_000))
    return statistics.median(a) / statistics.median(b), estimates[249], estimates[9749]


def geometric_mean(values: list[float]) -> float:
    return math.exp(sum(math.log(value) for value in values) / len(values))


class Runner:
    def __init__(self, work: Path):
        self.work = work
        self.environment = bench_env.cold_link_environment()

    def run(self, command: list[str], data: bytes | None = None) -> bytes:
        result = subprocess.run(command, cwd=self.work, env=self.environment, input=data,
                                capture_output=True, timeout=60)
        if result.returncode:
            raise RuntimeError(f"{command}: exit {result.returncode}: {result.stderr[-2000:]!r}")
        return result.stdout

    def smoke(self, case: str, program: Path) -> bytes:
        """Run the linked program on a small input; its answer must not depend on the linker."""
        if case == "libLLVM.dylib":
            return self.run([sys.executable, "-c", "import ctypes, sys; "
                             "print(ctypes.CDLL(sys.argv[1]).LLVMGetGlobalContext() != 0)", str(program)])
        if case == "clang-21":
            source = self.work / "compiler-smoke.c"
            source.write_text("int answer(void) { return 42; }\n")
            return self.run([str(program), "-S", "-O1", "-o", "-", str(source)])
        if case == "lld":
            return self.run([str(program), "-flavor", "darwin", "--version"])
        if case == "swift-format":
            return self.run([str(program), "format", "--assume-filename", "main.swift"], b"func f()->Int {42}\n")
        if case.startswith("ruff-"):
            return self.run([str(program), "format", "--isolated", "-"], b"def f( ):return 42\n")
        if case.startswith("typst-"):
            source = self.work / "document.typ"
            source.write_text("= Bald benchmark\nThe answer is #calc.pow(2, 3).\n")
            image = program.with_suffix(".svg")
            self.run([str(program), "compile", str(source), str(image)])
            return image.read_bytes()
        if case.startswith("rg-"):
            return self.run([str(program), "--no-config", "answer"], b"answer\nwrong\n")
        return self.run([str(program), "--version"])

    def measure(self, case: str, args: list[str], linkers: dict[str, str], rounds: int) -> dict:
        outputs = {name: self.work / f"{case}-{name}" / case.split("-")[0] for name in linkers}
        commands = {name: [program, *args, "-o", str(outputs[name])] for name, program in linkers.items()}

        def link(name: str) -> float:
            bench_exec.remove_output(outputs[name])
            ms, code, drained, diagnostic = bench_exec.run(commands[name], cwd=self.work,
                                                           environment=self.environment)
            if code or not drained or not outputs[name].is_file():
                raise RuntimeError(f"{case} {name}: exit={code} drained={drained}\n{diagnostic}")
            return ms

        def check() -> None:
            answers = {name: self.smoke(case, outputs[name]) for name in linkers}
            if len(set(answers.values())) != 1:
                raise RuntimeError(f"{case}: outputs differ: {answers}")

        for name, output in outputs.items():
            output.parent.mkdir(exist_ok=True)
            link(name)
        check()
        samples: dict[str, list[float]] = {name: [] for name in linkers}
        names = list(linkers)
        for index in range(rounds):
            offset = index % len(names)
            for name in names[offset:] + names[:offset]:
                samples[name].append(link(name))
        if rounds:
            check()
        return {"samples": samples, "medians": {name: statistics.median(times) for name, times in samples.items()
                                                if times}}


def fetch(case: str, root: Path, allow_host_differences: bool) -> None:
    command = [str(SCRIPTS / "artifacts.py"), "fetch", case, "--platform", "macos-arm64", "--root", str(root)]
    if allow_host_differences:
        command.append("--allow-host-differences")
    subprocess.run(["uv", "run", "--script", *command], check=True)


def default_lld() -> str:
    return shutil.which("ld64.lld") or "/opt/homebrew/opt/lld/bin/ld64.lld"


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("cases", nargs="*", metavar="CASE", help=f"any of {', '.join([*SCORECARD, *EXTRA])}")
    parser.add_argument("--bald", default=str(SCRIPTS.parent / "target/release/bald"))
    parser.add_argument("--apple", help="Apple ld (default: xcrun --find ld)")
    parser.add_argument("--lld", default=default_lld(), help="ld64.lld, or '' to leave it out")
    parser.add_argument("--root", type=Path, default=Path.home() / "bald-workloads",
                        help="where captures are, or are fetched to")
    parser.add_argument("--rounds", type=int, default=11)
    parser.add_argument("--no-fetch", action="store_true", help="fail rather than fetch a missing capture")
    parser.add_argument("--allow-host-differences", action="store_true",
                        help="fetch even when this Xcode or SDK differs from the capture's")
    parser.add_argument("--work", type=Path, help="link outputs (default: a temporary directory)")
    parser.add_argument("--json", type=Path, help="write every sample here")
    args = parser.parse_args()
    if sys.platform != "darwin":
        parser.error("Mach-O captures replay on macOS only")
    cases = args.cases or list(SCORECARD)
    unknown = [case for case in cases if case not in SCORECARD and case not in EXTRA]
    if unknown:
        parser.error(f"unknown case {unknown[0]}")
    apple = args.apple or subprocess.check_output(["xcrun", "--find", "ld"], text=True).strip()
    linkers = {"bald": str(Path(args.bald).resolve()), "apple": apple}
    if args.lld:
        linkers["lld"] = args.lld
    for name, program in linkers.items():
        if not Path(program).is_file():
            parser.error(f"{name} linker {program} does not exist")
    root = args.root.expanduser().resolve()
    for case in cases:
        if not (root / case / "links/exe.args").is_file():
            if args.no_fetch:
                parser.error(f"{root / case} is missing")
            fetch(case, root, args.allow_host_differences)

    results, failures = {}, {}
    with tempfile.TemporaryDirectory(prefix="bald-macho-captures-") as temporary:
        work = (args.work or Path(temporary)).resolve()
        work.mkdir(parents=True, exist_ok=True)
        runner = Runner(work)
        for case in cases:
            label = SCORECARD.get(case) or EXTRA[case]
            try:
                record = runner.measure(case, read_args(root / case / "links/exe.args", case in LLVM),
                                        linkers, args.rounds)
            except Exception as error:  # report the rest of the rows
                print(f"{case}: FAILED {error}", flush=True)
                failures[case] = str(error)
                continue
            results[case] = {"label": label, **record}
            medians = ", ".join(f"{name} {ms:.1f} ms" for name, ms in record["medians"].items())
            print(f"{case}: outputs agree{'; ' + medians if medians else ''}", flush=True)
    if args.json:
        args.json.write_text(json.dumps({"linkers": linkers, "rounds": args.rounds, "results": results,
                                         "failures": failures}, indent=2) + "\n")
    if args.rounds >= 3 and results:
        others = [name for name in linkers if name != "bald"]
        headings = {"apple": "Apple `ld`", "lld": "`ld64.lld`"}
        print(f"\n| Program | Bald | {' | '.join(headings[name] for name in others)} |\n"
              f"|---|---:|{'---:|' * len(others)}")
        point: dict[str, list[float]] = {name: [] for name in others}
        for record in results.values():
            samples = record["samples"]
            cells = []
            for name in others:
                estimate = ratio(samples[name], samples["bald"])
                point[name].append(estimate[0])
                cells.append("{:.2f} [{:.2f}, {:.2f}]".format(*estimate))
            print(f"| {record['label']} | {record['medians']['bald']:.0f} ms | {' | '.join(cells)} |")
        means = ", ".join(f"{geometric_mean(values):.2f}x vs {headings[name]}" for name, values in point.items())
        print(f"\nGeometric means over {len(results)} rows: {means}")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
