"""Print Cargo target arguments for one shard of the bald linker suite."""

import argparse
import json
from pathlib import Path
import subprocess


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--windows", "--three-way", dest="three_way", action="store_true",
                        help="use the three-way linker shard split")
    parser.add_argument("shard", choices=("1", "2", "3"))
    args = parser.parse_args()
    if args.shard == "3" and not args.three_way:
        parser.error("shard 3 requires --three-way (or --windows)")
    metadata = subprocess.check_output(["cargo", "metadata", "--locked", "--no-deps", "--format-version", "1"])
    package = next(package for package in json.loads(metadata)["packages"] if package["name"] == "bald")
    first_shard = set(Path(".github/linker-test-shard-1.txt").read_text().splitlines())
    # Move heavy targets from shards 1 and 2 into shard 3.
    # Keep new targets in shard 2 until the timings warrant moving them.
    third_shard = set(Path(".github/windows-linker-test-shard-3.txt").read_text().splitlines()) if args.three_way else set()
    arguments = []
    for target in package["targets"]:
        kind = target["kind"]
        if target["doctest"] or (target["test"] and kind not in (["bin"], ["test"])):
            raise SystemExit(f"Unsupported linker test target: {target}")
        name = target["name"]
        shard = "3" if name in third_shard else "1" if name in first_shard else "2"
        if target["test"] and shard == args.shard:
            arguments.extend(("--bin" if kind == ["bin"] else "--test", name))
    if not arguments:
        raise SystemExit(f"No linker test targets selected for shard {args.shard}")
    print(*arguments, sep="\n")


if __name__ == "__main__":
    main()
