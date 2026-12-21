#!/usr/bin/env python3
"""Extract WebAssembly wrapper selection at archive handoff."""

import argparse
import csv
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CATALOG = ROOT / "scripts/wasm-wrap-aeneas-mutations.tsv"
CASES = ["WrapReal", "WrapAlias", "WrapUnder", "WrapMatch", "WrapPresent", "WrapQuery",
         "WrapEither", "WrapAppend", "WrapPast", "WrapStep", "WrapFinish"]


def catalog():
    with CATALOG.open(newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t", quoting=csv.QUOTE_NONE))
    if [row.get("case") for row in rows] != CASES:
        raise ValueError("missing, duplicate or unexpected wrap resolution mutation")
    for row in rows:
        if (set(row) != {"case", "before", "after", "clean", "mutant"}
                or not all(row.values()) or row["before"] == row["after"] or row["clean"] == row["mutant"]):
            raise ValueError(f"invalid wrap resolution mutation {row}")
    return rows


def project(edit=None):
    source = (ROOT / "crates/bald-wasm-names/src/wrapping.rs").read_text()
    start = source.index("    pub fn resolve(")
    constructor = source[start:source.index("\n    }", start) + 6]
    # The BTreeSet is used to deduplicate requests before resolution.
    # Keep the original order vector and constructor. Include every
    # subsequent method, including the private alias parser.
    field = next(line for line in source.splitlines() if line.strip() == "order: Vec<String>,")
    text = ("pub struct WrapNames {\n" + field + "\n}\nimpl WrapNames {\n"
            + constructor + "\n}\n\n" + source[source.index("fn alias_target("):])
    if "#[cfg(kani)]" in text:
        raise ValueError("unexpected harness in archive resolution")
    if edit:
        before = edit["before"]
        after = edit["after"]
        if edit["case"] in {"WrapStep", "WrapFinish"}:
            before += "\n"
            after += "\n"
        if text.count(before) != 1:
            raise ValueError(f"missing or ambiguous edit {edit['case']}")
        text = text.replace(before, after)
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
    Path("wrap.rs").write_text(project(edit))


if __name__ == "__main__":
    main()
