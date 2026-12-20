"""Compare two parse_cost examples with matched samples on a quiet CPU.

Build the same example against each revision. See clanker-docs/cli-option-precedence.md.
"""

import argparse
from pathlib import Path
import statistics
import subprocess

import bench_env
import bench_stats


def sample(binary, driver, groups, paths, calls, env):
    # Each process does 100 warm-up calls before starting its own timer.
    command = [binary, driver, str(groups), str(paths), str(calls)]
    elapsed = int(subprocess.check_output(command, env=env))
    if elapsed <= 0:
        raise ValueError(f"invalid sample from {binary}")
    return elapsed / calls


def compare(baseline, candidate, pairs):
    env = bench_env.thread_environment(bench_env.cold_link_environment(), 1)
    print("driver groups paths   base ns   head ns    head/base   95% interval")
    for driver in ("elf", "mingw", "coff"):
        for groups, paths, calls in ((1, 0, 10000), (64, 0, 400), (1, 320, 3000)):
            before, after = [], []
            key = f"parse_cost:{driver}:{groups}:{paths}"
            for order in bench_stats.balanced_pair_orders(pairs, key):
                for arm in order:
                    binary, samples = (baseline, before) if arm == "A" else (candidate, after)
                    samples.append(sample(binary, driver, groups, paths, calls, env))
            ratio, low, high = bench_stats.paired_ratio(before, after)
            print(f"{driver:6} {groups:6} {paths:5} {statistics.median(before):9.1f} "
                  f"{statistics.median(after):9.1f} {ratio:12.4f}   [{low:.4f}, {high:.4f}]", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--pairs", type=int, default=24)
    args = parser.parse_args()
    if args.pairs < 2:
        parser.error("--pairs must be at least 2")
    compare(args.baseline.resolve(strict=True), args.candidate.resolve(strict=True), args.pairs)
