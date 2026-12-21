#!/usr/bin/env python3
"""Extract worker bitmaps and check the reserve at each materialization write."""

import argparse
import csv
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CATALOG = ROOT / "scripts/wasm-marks-aeneas-mutations.tsv"
CASES = [
    "BitWeight", "BitIndex", "BitMask", "BitUpdate", "BitCount", "BitDuplicate", "BitQuery", "BitEnd",
    "BitRow", "BitStart", "BitRange", "BitVisit", "BitSparse", "BitPeel", "BitFull", "BitBudget",
]
METHODS = ["from_bits", "insert", "contains", "into_sorted_positions", "materialize_bits"]


def catalog():
    with CATALOG.open(newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t", quoting=csv.QUOTE_NONE))
    if [row.get("case") for row in rows] != CASES:
        raise ValueError("missing, duplicate or unexpected bitmap mutation")
    for row in rows:
        if (set(row) != {"case", "file", "before", "after", "clean", "mutant"}
                or not all(row.values()) or row["file"] not in METHODS
                or row["before"] == row["after"] or row["clean"] == row["mutant"]):
            raise ValueError(f"invalid bitmap mutation {row}")
    return rows


def once(source, old, new):
    if source.count(old) != 1:
        raise ValueError(f"missing or ambiguous Rust fragment {old}")
    return source.replace(old, new)


def method(source, name):
    signature = "fn " + name + "("
    if source.count(signature) != 1:
        raise ValueError(f"missing or ambiguous method {name}")
    start = source.rindex("\n", 0, source.index(signature)) + 1
    text = source[start:source.index("\n    }", start) + 6]
    if name in {"insert", "contains", "into_sorted_positions"}:
        # Keep the original Bits match arm and make both unreachable
        # representations fail if a proof ever follows either branch.
        start = text.index("            Self::Ordered(")
        end = text.index("            Self::Bits {", start)
        text = text[:start] + "            Self::Ordered(_) | Self::Dense { .. } => panic!(),\n" + text[end:]
    return text


def checked(text):
    # The Vec model records the elements but erases the capacity. Observe
    # the actual expression passed to the constructor in a second run.
    text = once(text, "fn materialize_bits(", "fn audit_bits(")
    [(call, size)] = re.findall(r"(let mut positions = Vec::with_capacity\(([^;]+)\);)", text)
    text = once(text, call, f"let reserve = {size};\n        let mut positions = Vec::with_capacity(reserve);")
    text = once(text, "positions.push(",
                "assert!(positions.len() < reserve);\n                        positions.push(")
    text = once(text, "positions.extend(",
                "assert!(positions.len() + width <= reserve);\n                    positions.extend(")
    text = once(text, "debug_assert_eq!(positions.len(), count);", "assert!(positions.len() == reserve);")
    if len(re.findall(r"\bpositions\b", text)) != 7:
        raise ValueError("unaccounted use of the reserved vector")
    return text


def project(edit=None):
    binary = (ROOT / "crates/bald-wasm-binary/src/lib.rs").read_text()
    [ref] = re.findall(r"^pub type Ref = .*;$", binary, re.M)
    source = (ROOT / "crates/bald-wasm-values/src/reachable.rs").read_text()
    enum = source[source.index("pub enum Reachable {"):source.index("impl Reachable {")]
    enum = once(once(enum, "RaggedSet", "()"), "RaggedTable<bool>", "()")
    methods = {name: method(source, name) for name in METHODS}
    if edit:
        name = edit["file"]
        methods[name] = once(methods[name], edit["before"], edit["after"])
    methods["audit_bits"] = checked(methods["materialize_bits"])
    return ref + "\n\n" + enum + "impl Reachable {\n" + "\n".join(methods.values()) + "\n}\n"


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
                raise ValueError(f"unreachable edit {row['case']}")
        return
    edit = next((r for r in rows if r["case"] == args.case), None)
    Path("bitmap.rs").write_text(project(edit))


if __name__ == "__main__":
    main()
