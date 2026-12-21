#!/usr/bin/env python3
"""Extract stable counting order for WebAssembly segment ranks."""

import argparse
import csv
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CATALOG = ROOT / "scripts/wasm-order-aeneas-mutations.tsv"
CASES = ["RankSeed", "RankKey", "RankWhen", "RankBucket", "RankCount", "RankPrefix",
         "RankTotal", "RankSlot", "RankStore", "RankId", "RankAdvance"]


def catalog():
    with CATALOG.open(newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t", quoting=csv.QUOTE_NONE))
    if [row.get("case") for row in rows] != CASES:
        raise ValueError("missing, duplicate or unexpected counting order mutation")
    for row in rows:
        if (set(row) != {"case", "before", "after", "clean", "mutant"}
                or not all(row.values()) or row["before"] == row["after"] or row["clean"] == row["mutant"]):
            raise ValueError(f"invalid counting order mutation {row}")
    return rows


def project(edit=None):
    source = (ROOT / "crates/bald-wasm-data-order/src/data_order.rs").read_text()
    if source.count("fn counting_order(") != 1:
        raise ValueError("missing or ambiguous counting order function")
    start = source.index("fn counting_order(")
    text = source[start:source.index("\n}", start) + 2] + "\n"
    if edit:
        if text.count(edit["before"]) != 1:
            raise ValueError(f"missing or ambiguous edit {edit['case']}")
        text = text.replace(edit["before"], edit["after"])
    return text


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--check", action="store_true")
    action.add_argument("--case", choices=CASES)
    args = parser.parse_args()
    rows = catalog()
    if args.check:
        clean = project()
        for row in rows:
            if project(row) == clean:
                raise ValueError(f"unchanged projection for {row['case']}")
        return
    edit = next((row for row in rows if row["case"] == args.case), None)
    Path("counting.rs").write_text(project(edit))


if __name__ == "__main__":
    main()
