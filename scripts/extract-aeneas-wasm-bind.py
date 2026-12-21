#!/usr/bin/env python3
"""Extract atomic element binding for WebAssembly."""

import argparse
import csv
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CATALOG = ROOT / "scripts/wasm-bind-aeneas-mutations.tsv"
CASES = ["BindCode", "BindHeap", "BindBound", "BindBadType", "BindRollback", "BindLookup",
         "BindMissing", "BindKind", "BindSaved", "BindSkip", "BindValue", "BindPublish",
         "BindDirect", "BindSingle"]


def catalog():
    with CATALOG.open(newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t", quoting=csv.QUOTE_NONE))
    if [row.get("case") for row in rows] != CASES:
        raise ValueError("missing, duplicate or unexpected element binding mutation")
    for row in rows:
        if (set(row) != {"case", "before", "after", "clean", "mutant"}
                or not all(row.values()) or row["before"] == row["after"] or row["clean"] == row["mutant"]):
            raise ValueError(f"invalid element binding mutation {row}")
    return rows


def project(edit=None):
    source = (ROOT / "crates/bald-wasm-const-expr/src/lib.rs").read_text()
    # Keep all record fields and variants, the code table and bind_with
    # itself. Omit unused derives and the surrounding parser and writer.
    defs = source[source.index("#[derive(Clone, Copy"):source.index("impl Expression {")]
    defs = defs.replace("#[derive(Clone, Copy, Debug, PartialEq, Eq)]", "#[derive(Clone, Copy)]")
    for annotation in ("#[derive(Debug)]", "#[derive(Debug, Default)]"):
        defs = defs.replace(annotation + "\n", "")
    if source.count("    fn bind_with(") != 1:
        raise ValueError("missing or ambiguous element binding")
    start = source.index("    fn bind_with(")
    text = defs + "impl Expression {\n" + source[start:source.index("\n    }", start) + 6] + "\n}\n"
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
    Path("element.rs").write_text(project(edit))


if __name__ == "__main__":
    main()
