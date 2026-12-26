"""Time two native LinkReferenceCompare builds on Linux and compare their answers.

Pass the good output, optionally damaged copies, then -- and the original linker
arguments. Time the good file alone and repeated under one plan. Also check the
diagnostics of each damaged copy alone and between good files under one plan.
"""

import argparse
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
import time


def run(tool, args, cpus):
    # wait4 reports this child's peak, even when a previous run was larger.
    env = dict(os.environ, LEAN_NUM_THREADS=str(len(cpus)))
    with tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as err:
        start = time.monotonic()
        with subprocess.Popen(["taskset", "-c", ",".join(map(str, cpus)), tool, *args],
                              env=env, stdout=out, stderr=err) as process:
            _, status, usage = os.wait4(process.pid, 0)
            process.returncode = os.waitstatus_to_exitcode(status)
        elapsed = time.monotonic() - start
        out.seek(0)
        err.seek(0)
        return (process.returncode, out.read(), err.read()), (elapsed, usage.ru_utime + usage.ru_stime, usage.ru_maxrss)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cores", type=int, action="append", help="repeat to test several counts (default 1 and 4)")
    parser.add_argument("--runs", type=int, default=3)
    parser.add_argument("--copies", type=int, default=5)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    parser.add_argument("good")
    parser.add_argument("bad", nargs="*")
    if "--" not in sys.argv:
        parser.error("expected -- before the linker arguments")
    split = sys.argv.index("--")
    opts = parser.parse_args(sys.argv[1:split])
    link = sys.argv[split+1:]
    opts.cores = opts.cores or [1, 4]
    allowed = sorted(os.sched_getaffinity(0))
    if min(opts.runs, opts.copies, *opts.cores) < 1 or max(opts.cores) > len(allowed):
        parser.error("counts must be positive and cores must fit the affinity mask")

    tools = [opts.before.resolve(), opts.after.resolve()]
    expected = {}

    def check(name, tool, args, code, words=None):
        result, cost = run(tool, [*args, *link], cpus)
        if result[0] != code or result != expected.setdefault(name, result):
            raise SystemExit(f"{tool} {name}: got {result!r}, expected status {code} and {expected.get(name)!r}")
        if words and [line.partition(b" ")[0] for line in result[1].splitlines()] != words:
            raise SystemExit(f"{tool} {name}: unexpected verdicts {result!r}")
        return cost

    print("cores mode build median_wall_s median_cpu_s median_peak_KiB")
    for count in opts.cores:
        cpus = allowed[:count]
        for name, args, words in [
            ("single", [opts.good], None),
            ("each", ["--each", *([opts.good] * opts.copies), "--"], [b"same"] * opts.copies),
        ]:
            samples = [[], []]
            for i in range(opts.runs):
                for j in (0, 1) if i % 2 == 0 else (1, 0):
                    samples[j].append(check(name, tools[j], args, 0, words))
            for build, rows in zip(["before", "after"], samples):
                wall, cpu, rss = map(statistics.median, zip(*rows))
                print(count, name, build, f"{wall:.3f} {cpu:.3f} {rss:.0f}", flush=True)
        if opts.bad:
            for tool in tools:
                for path in opts.bad:
                    check(("single", path), tool, [path], 1)
                check("mixed", tool, ["--each", opts.good, *opts.bad, opts.good, "--"], 0,
                      [b"same", *([b"refused"] * len(opts.bad)), b"same"])
    for name, result in expected.items():
        if name != "each":
            print(name, result)


if __name__ == "__main__":
    main()
