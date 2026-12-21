#!/usr/bin/env python3
"""Project the indexed relocation query and the string address calculation."""

import argparse
import csv
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CATALOG = ROOT / "scripts/wasm-lookups-aeneas-mutations.tsv"
CASES = {
    "overlap": ["MapThreshold", "MapDuplicates", "MapWindow", "MapTouch", "MapEnd", "MapGap"],
    "pieces": ["PieceEdge", "PieceKey", "PiecePrev", "PieceDelta", "PiecePool", "PieceTarget",
               "PieceSlot", "PieceMissing"],
}


def catalog():
    with CATALOG.open(newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t", quoting=csv.QUOTE_NONE))
    expected = [(key, name) for key, cases in CASES.items() for name in cases]
    if [(row.get("module"), row.get("case")) for row in rows] != expected:
        raise ValueError("missing, duplicate or unexpected lookup mutation")
    for row in rows:
        if (set(row) != {"case", "module", "before", "after", "clean", "mutant"}
                or not all(row.values()) or row["before"] == row["after"] or row["clean"] == row["mutant"]):
            raise ValueError(f"invalid lookup mutation {row}")
    return rows


def item(source, marker, end="\n}"):
    if source.count(marker) != 1:
        raise ValueError(f"missing or ambiguous Rust item {marker}")
    start = source.index(marker)
    return source[start:source.index(end, start) + len(end)] + "\n"


def project(module, edit=None):
    if module == "overlap":
        text = (ROOT / "crates/bald-wasm-code-relocs/src/code_relocs.rs").read_text()
        result = item(text, "fn use_index(") + item(text, "fn indexed_overlap(")
    elif module == "pieces":
        text = (ROOT / "crates/bald-wasm-strings/src/strings.rs").read_text()
        fields = "".join(item(text, tag) for tag in ("pub struct Pool {", "struct Pieces {", "pub struct Strings {"))
        # Generalize the original single-key Kani stub to any key and
        # any piece index. Keep the production reads of both vectors.
        result = fields + """
struct PieceIndex {
    key: (usize, usize),
    id: usize,
}
impl PieceIndex {
    fn get(&self, key: (usize, usize)) -> Option<usize> {
        (key == self.key).then_some(self.id)
    }
}
impl Strings {
""" + item(text, "    fn address(&self, key:", "\n    }") + "}\n"
    else:
        raise ValueError(f"unexpected module {module}")
    if edit:
        if edit["module"] != module or result.count(edit["before"]) != 1:
            raise ValueError(f"missing or ambiguous edit {edit['case']}")
        result = result.replace(edit["before"], edit["after"])
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--check", action="store_true")
    action.add_argument("--module", choices=CASES)
    action.add_argument("--case", choices=sum(CASES.values(), []))
    args = parser.parse_args()
    rows = catalog()
    if args.check:
        for row in rows:
            module = row["module"]
            if project(module, row) == project(module):
                raise ValueError(f"unreachable edit {row['case']}")
        return
    edit = next((row for row in rows if row["case"] == args.case), None)
    module = args.module if edit is None else edit["module"]
    Path(f"{module}.rs").write_text(project(module, edit))


if __name__ == "__main__":
    main()
