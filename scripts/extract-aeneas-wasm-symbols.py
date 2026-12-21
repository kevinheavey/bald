#!/usr/bin/env python3
"""Extract WebAssembly signature selection, including search and writeback."""

import argparse
import csv
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "crates/bald-wasm-signature-variants/src/lib.rs"
CATALOG = ROOT / "scripts/wasm-symbols-aeneas-mutations.tsv"
CASES = ["X62", "X62.search", "X62.merge", "X62.rewrite", "X62.query"]


def catalog():
    with CATALOG.open(newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t", quoting=csv.QUOTE_NONE))
    if [row.get("case") for row in rows] != CASES:
        raise ValueError("missing, duplicate or unexpected signature mutation")
    for row in rows:
        if (set(row) != {"case", "file", "before", "after", "clean", "mutant"}
                or not all(row.values()) or row["file"] != "variants"
                or row["before"] == row["after"] or row["clean"] == row["mutant"]):
            raise ValueError(f"invalid signature mutation {row}")
    return rows


def project(edit=None):
    source = SOURCE.read_text()
    start = "/// A wasm-ld symbol variant of a name"
    end = "/// Signature class of a bitcode symbol"
    if source.count(start) != 1 or source.count(end) != 1 or source.index(start) >= source.index(end):
        raise ValueError("missing or ambiguous signature implementation")
    text = source[source.index(start):source.index(end)]
    if edit:
        if text.count(edit["before"]) != 1:
            raise ValueError(f"stale signature mutation {edit['case']}")
        text = text.replace(edit["before"], edit["after"])
    # Charon roots for the derived constructor and both public methods.
    return text + """pub fn new() -> Variants { Variants::default() }
pub fn submit(v: &mut Variants, class: u32, called: bool, definition: bool, weak: bool) {
    v.add(class, called, definition, weak);
}
pub fn demand(v: &Variants) -> bool { v.undefined() }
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
                raise ValueError(f"ineffective signature mutation {row['case']}")
    else:
        edit = next((row for row in rows if row["case"] == args.case), None)
        Path("variants.rs").write_text(project(edit))


if __name__ == "__main__":
    main()
