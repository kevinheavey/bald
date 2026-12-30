#!/usr/bin/env python3
"""Turn a verified inventory gap and pinned release indexes into plan.py input."""

import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path

import pyarrow.parquet as pq

import plan
from restore_worker import verify
from validate import PINS


def release(root, file, columns):
    path = root / file
    verify(path, PINS["release_files"][file])
    return pq.ParquetFile(path).read(columns=columns).to_pylist()


def source_index(root):
    sources = defaultdict(dict)
    for row in release(root, "src/sources.parquet", ["cpv", "file", "size", "sha256"]):
        group = sources[row["cpv"]]
        name = Path(row["file"]).name
        if group.setdefault(name, row) != row:
            raise ValueError(f"ambiguous distfile {name}")
    return sources


def candidates(root, gaps, skip):
    packages = {r["cpv"]: r for r in release(root, "packages.parquet",
                ["cpv", "cp", "seconds", "license", "restrict", "tree_commit", "build_ok"])}
    counts = defaultdict(Counter)
    for r in release(root, "invocations.parquet", ["cpv", "role", "exit", "output"]):
        if r["exit"] == 0 and r["role"] not in ("configure-probe", "relocatable") and r["output"] != "/dev/null":
            counts[r["cpv"]][r["role"]] += 1
    sources = source_index(root)
    for line in (gaps / "queue.jsonl").read_text().splitlines():
        gap = json.loads(line)
        cpv = gap["cpv"]
        if gap["debug_roles"] or gap["shards"]:
            raise ValueError(f"already published {cpv}")
        if cpv in skip or not counts[cpv] or not packages[cpv]["build_ok"]:
            continue
        row = packages[cpv].copy()
        del row["build_ok"]
        files = sources[cpv].values() if gap["source"] == "indexed" else []
        yield dict(row, links=counts[cpv].total(), shipped=counts[cpv]["shipped"],
                   files=len(files), bytes=sum(f["size"] for f in files))


def select(args):
    info = json.loads((args.inventory / "summary.json").read_text())
    if info["sources_revision"] != plan.SOURCES:
        raise ValueError("wrong source revision")
    skip = set(args.in_flight.read_text().split()) if args.in_flight else set()
    rows = list(candidates(args.release, args.inventory, skip))
    args.csv = args.out.with_suffix(args.out.suffix + ".csv")
    if args.out.exists() or args.csv.exists():
        raise FileExistsError("choose a fresh queue path")
    plan.write_csv(args.csv, rows)
    args.revision = info["revision"]
    return plan.plan(args)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--release", required=True, type=Path)
    parser.add_argument("--inventory", required=True, type=Path)
    parser.add_argument("--in-flight", type=Path, help="one reserved CPV per line")
    parser.add_argument("--workers", required=True, type=int)
    parser.add_argument("--out", required=True, type=Path)
    print(json.dumps(select(parser.parse_args())["counts"]))
