#!/usr/bin/env python3
"""Translate the memory policy with its two reporting paths and all five public accessors."""

import argparse
import csv
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "crates/bald-wasm-memory-policy/src/lib.rs"
CATALOG = ROOT / "scripts/wasm-limits-aeneas-mutations.tsv"
CASES = [
    "LimitCursor", "LimitRequest", "LimitCeiling", "LimitLower", "LimitZero",
    "LimitPic", "LimitPages", "LimitLast", "LimitList", "LimitFormat",
]


def catalog():
    with CATALOG.open(newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t", quoting=csv.QUOTE_NONE))
    if [row.get("case") for row in rows] != CASES:
        raise ValueError("missing, duplicate or unexpected memory limits mutation")
    for row in rows:
        if (set(row) != {"case", "file", "before", "after", "clean", "mutant"}
                or not all(row.values()) or row["file"] != "limits"
                or row["before"] == row["after"] or row["clean"] == row["mutant"]):
            raise ValueError(f"invalid memory limits mutation {row}")
    return rows


def replace(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"missing or ambiguous memory policy fragment {old!r}")
    return text.replace(old, new)


def project(edit=None):
    # Exclude argument parsing and the text rendering of typed diagnostics.
    # All checks, both reporters and the retry after a rejection are unchanged.
    text = replace(SOURCE.read_text(), "pub mod args;", "")
    text = replace(text, "use std::fmt;", "")
    start = text.index("impl fmt::Display for LimitError {")
    end = text.index("impl std::error::Error for LimitError {}", start)
    text = text[:start] + text[text.index("\n", end):]
    if edit is not None:
        text = replace(text, edit["before"], edit["after"])
    return text + """
pub fn evaluate(config: &MemoryConfig, base: u64, wide: bool, shared: bool, pic: bool)
    -> Result<MemoryType, Vec<LimitError>>
{
    match config.limits(base, wide, shared, pic) {
        Ok(m) => Ok(m),
        Err(e) => Err(e.diagnostics()),
    }
}

pub fn observe(m: MemoryType) -> (u64, Option<u64>, PageSize, bool, bool) {
    (m.initial(), m.maximum(), m.page(), m.memory64(), m.shared())
}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--case", choices=CASES)
    args = parser.parse_args()
    rows = catalog()
    if args.check:
        clean = project()
        for row in rows:
            if project(row) == clean:
                raise ValueError(f"ineffective memory limits mutation {row['case']}")
    else:
        edit = next((row for row in rows if row["case"] == args.case), None)
        Path("limits.rs").write_text(project(edit))


if __name__ == "__main__":
    main()
