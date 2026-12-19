"""Print Cargo --exclude arguments to select one balanced shard of workspace crates."""

import argparse
import json
import subprocess


def shard_assignments(packages: list[dict], shards: int) -> dict[str, int]:
    """Deterministically partition non-bald packages into balanced shards by test target count."""
    weighted = []
    for package in packages:
        name = package["name"]
        if name == "bald":
            continue
        # Weight each crate by its test/lib target count (each compiles a harness).
        weight = max(1, sum(1 for target in package["targets"] if target.get("test")))
        weighted.append((weight, name))
    # Longest-processing-time-first with deterministic alphabetical tie-breaking.
    weighted.sort(key=lambda item: (-item[0], item[1]))
    loads = [0] * shards
    assignment: dict[str, int] = {}
    for weight, name in weighted:
        bucket = min(range(shards), key=lambda idx: (loads[idx], idx))
        loads[bucket] += weight
        assignment[name] = bucket + 1
    return assignment


def glob_excludes(packages: list[dict], shard: int) -> list[str]:
    """Return compact Cargo --exclude glob arguments partitioning non-bald crates 2-way."""
    shard1 = []
    shard2 = []
    extra_shard1 = []
    for package in packages:
        name = package["name"]
        if name == "bald":
            continue
        if name.startswith("bald-") and len(name) > 5 and "a" <= name[5] <= "m":
            shard1.append(name)
        elif name.startswith("bald-") and len(name) > 5 and "n" <= name[5] <= "z":
            shard2.append(name)
        else:
            # Keep any non-bald-[a-z]* crate in shard 1 so no package is ever dropped.
            shard1.append(name)
            extra_shard1.append(name)
    if not shard1 or not shard2:
        raise SystemExit(f"Empty glob workspace shard: shard1={len(shard1)}, shard2={len(shard2)}")
    if shard == 1:
        return ["--exclude=bald", "--exclude=bald-[n-z]*"]
    return ["--exclude=bald", "--exclude=bald-[a-m]*", *(f"--exclude={name}" for name in sorted(extra_shard1))]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--glob",
        action="store_true",
        help="emit compact Cargo --exclude glob patterns (2-way split, safe for Windows CLI limits)",
    )
    parser.add_argument("shard", type=int, help="1-based shard index")
    parser.add_argument("shards", type=int, help="total number of shards")
    args = parser.parse_args()
    if args.shards < 2 or not 1 <= args.shard <= args.shards:
        parser.error("expected 1 <= shard <= shards and shards >= 2")
    if args.glob and args.shards != 2:
        parser.error("--glob currently requires shards == 2")
    metadata = subprocess.check_output(
        ["cargo", "metadata", "--locked", "--no-deps", "--format-version", "1"]
    )
    packages = json.loads(metadata)["packages"]
    if args.glob:
        print(*glob_excludes(packages, args.shard), sep="\n")
        return
    assignment = shard_assignments(packages, args.shards)
    selected = [name for name, bucket in assignment.items() if bucket == args.shard]
    if not selected:
        raise SystemExit(f"No workspace packages selected for shard {args.shard}/{args.shards}")
    excluded = sorted(name for name, bucket in assignment.items() if bucket != args.shard)
    print("--exclude=bald")
    for name in excluded:
        print(f"--exclude={name}")


if __name__ == "__main__":
    main()
