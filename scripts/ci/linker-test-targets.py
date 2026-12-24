"""Print Cargo target arguments for one shard of the bald linker suite."""

import argparse
import json
from pathlib import Path
import subprocess


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--windows", "--three-way", dest="three_way", action="store_true",
                        help="use the three-way linker shard split")
    parser.add_argument("--four-way", dest="four_way", action="store_true",
                        help="use the four-way linker shard split")
    parser.add_argument("--linux", action="store_true", help="also even out the four shards for the timings on Linux")
    parser.add_argument("shard", choices=("1", "2", "3", "4"))
    args = parser.parse_args()
    if args.linux and not args.four_way:
        parser.error("--linux requires --four-way")
    if args.four_way:
        args.three_way = True
    if args.shard == "3" and not args.three_way:
        parser.error("shard 3 requires --three-way, --four-way, or --windows")
    if args.shard == "4" and not args.four_way:
        parser.error("shard 4 requires --four-way")
    metadata = subprocess.check_output(["cargo", "metadata", "--locked", "--no-deps", "--format-version", "1"])
    package = next(package for package in json.loads(metadata)["packages"] if package["name"] == "bald")
    first_shard = set(Path(".github/linker-test-shard-1.txt").read_text().splitlines())
    # Move heavy targets from shards 1 and 2 into shards 3 and 4.
    # Keep new targets in shard 2 until the timings warrant moving them.
    third_shard = set(Path(".github/windows-linker-test-shard-3.txt").read_text().splitlines()) if args.three_way else set()
    fourth_shard = set(Path(".github/linker-test-shard-4.txt").read_text().splitlines()) if args.four_way else set()
    # The other systems skip many of these tests, or run them at other speeds.
    moved = dict(reversed(line.split()) for line in Path(".github/linux-linker-test-shards.txt").read_text().splitlines()
                 if args.linux and not line.startswith("#"))
    if unknown := set(moved) - {target["name"] for target in package["targets"]}:
        raise SystemExit(f"No such linker test targets: {sorted(unknown)}")
    arguments = []
    for target in package["targets"]:
        kind = target["kind"]
        if target["doctest"] or (target["test"] and kind not in (["bin"], ["test"])):
            raise SystemExit(f"Unsupported linker test target: {target}")
        name = target["name"]
        if name in moved:
            shard = moved[name]
        elif name in fourth_shard:
            shard = "4"
        elif name in third_shard:
            shard = "3"
        elif name in first_shard:
            shard = "1"
        else:
            shard = "2"
        if target["test"] and shard == args.shard:
            arguments.extend(("--bin" if kind == ["bin"] else "--test", name))
    if not arguments:
        raise SystemExit(f"No linker test targets selected for shard {args.shard}")
    print(*arguments, sep="\n")


if __name__ == "__main__":
    main()
