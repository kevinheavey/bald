#!/usr/bin/env python3
"""Validate the allocator fault catalog and stage an unmodified or edited crate."""

import argparse
import csv
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CRATE = ROOT / "crates/bald-elf-replace-spans/src"
CASES = ["X139", "RelroFirst", "MinWord", "EmptyTls", "TailFit", "PrefixFit", "RoomFit", "OpenFull"]


def sources(case):
    files = {name: (CRATE / name).read_text() for name in ("lib.rs", "cursor.rs")}
    with (ROOT / "scripts/spans-aeneas-mutations.tsv").open(newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t", quoting=csv.QUOTE_NONE))
    if [r.get("case") for r in rows] != CASES:
        raise ValueError("unexpected allocation fault catalog")
    for row in rows:
        if (list(row) != ["case", "file", "before", "after", "clean", "mutant", "module", "theorem"]
                or not all(row.values()) or row["before"] == row["after"] or row["clean"] == row["mutant"]
                or files[row["file"]].count(row["before"]) != 1):
            raise ValueError(f"invalid or ambiguous allocator mutation {row}")
    if case:
        row, = [r for r in rows if r["case"] == case]
        name = row["file"]
        files[name] = files[name].replace(row["before"], row["after"])
    return files


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case", choices=CASES)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    files = sources(args.case)
    if not args.check:
        for name, source in files.items():
            with Path(name).open("x") as stream:
                stream.write(source)


if __name__ == "__main__":
    main()
