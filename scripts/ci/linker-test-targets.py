"""Print Cargo target arguments for one shard of the bald linker suite."""

import argparse
import json
from pathlib import Path
import subprocess


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--windows", action="store_true", help="use the three-way Windows split")
    parser.add_argument("shard", choices=("1", "2", "3"))
    args = parser.parse_args()
    if args.shard == "3" and not args.windows:
        parser.error("shard 3 requires --windows")
    metadata = subprocess.check_output(["cargo", "metadata", "--locked", "--no-deps", "--format-version", "1"])
    package = next(package for package in json.loads(metadata)["packages"] if package["name"] == "bald")
    first_shard = set(Path(".github/linker-test-shard-1.txt").read_text().splitlines())
    # On Windows, move about three minutes from each of the two shards.
    # Keep new targets in shard 2 until the timings warrant moving them.
    third_shard = set(Path(".github/windows-linker-test-shard-3.txt").read_text().splitlines()) if args.windows else set()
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
