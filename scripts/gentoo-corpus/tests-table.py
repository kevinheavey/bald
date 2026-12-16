#!/usr/bin/env python3
# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow"]
# ///
"""Write the part 2 test-suite outcomes (run-tests.py results) as one parquet table.

One row per sampled package: the verdict, and for each arm (reference linker,
Bald) the build and test exit statuses, the parsed pass/fail/skip counts and
the number of links. `--bald-commit` names the Bald build used, and
`--rerun-commit DIR` the build used for packages whose earlier results were
moved to DIR (the reruns).
"""

import argparse
import json
from pathlib import Path

import pyarrow as pa
import pyarrow.parquet as pq


def arm(row: dict, prefix: str, result) -> None:
    result = result if isinstance(result, dict) else {}
    counts = result.get("counts") or {}
    row[f"{prefix}_build_exit"] = result.get("build_exit")
    row[f"{prefix}_test_exit"] = result.get("test_exit")
    row[f"{prefix}_links"] = result.get("links")
    row[f"{prefix}_seconds"] = result.get("seconds")
    for key in ("pass", "fail", "skip"):
        row[f"{prefix}_{key}"] = counts.get(key) if counts else None


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("results", type=Path, help="run-tests.py --results directory")
    ap.add_argument("out", type=Path)
    ap.add_argument("--bald-commit", required=True)
    ap.add_argument("--rerun", type=Path, help="directory holding superseded results")
    ap.add_argument("--rerun-commit")
    args = ap.parse_args()

    reruns = {p.name for p in args.rerun.iterdir()} if args.rerun else set()
    sample = {json.loads(line)["cp"]: json.loads(line)
              for line in (args.results / "sample.jsonl").read_text().splitlines()}
    rows = []
    for cp, meta in sorted(sample.items()):
        name = cp.replace("/", "__")
        r = json.loads((args.results / "pkgs" / name / "result.json").read_text())
        row = {
            "package": cp,
            "cpv": r["cpv"],
            "build_system": r["build_system"],
            "stratum": meta["stratum"],
            "reference_mode": r["mode"],
            "status": r["status"],
            "reason": r.get("reason"),
            "bald_commit": args.rerun_commit if name in reruns else args.bald_commit,
        }
        arm(row, "reference", r.get("ref"))
        arm(row, "bald", r.get("bald"))
        row["fail_both"] = list(r.get("both_fail") or [])
        row["fail_reference_only"] = list(r.get("ref_only_fail") or [])
        row["fail_bald_only"] = list(r.get("confirmed") or [])
        rows.append(row)
    table = pa.Table.from_pylist(rows)
    table = table.replace_schema_metadata({
        "seed": str(next(iter(sample.values()))["seed"]),
        "pool": str(next(iter(sample.values()))["pool"]),
    })
    pq.write_table(table, args.out, compression="zstd")
    print(f"{len(rows)} rows -> {args.out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
