#!/usr/bin/env python3
"""Project section offsets, memory claims and saved relocation records from Rust."""

import argparse
import csv
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CRATES = ROOT / "crates"
CATALOG = ROOT / "scripts/wasm-reuse-aeneas-mutations.tsv"
CASES = ["WAS1", "WAS1.caller", "WAS1.field", "WAS1.body", "WAS1.last", "WAS1.payload",
         "WAS4", "WAS4.bound", "WAS4.insert", "WAS7", "WAS7.count", "WAS7.tail",
         "WAS7.width", "WAS7.index"]
FILES = {
    "reframe": "bald-wasm-incr-reframe/src/lib.rs",
    "claims": "bald-wasm-replace-check/src/indices.rs",
    "patch": "bald-wasm-partial-patch/src/reuse.rs",
    "object": "bald-wasm-object/src/object.rs",
    "width": "bald-wasm-reloc-field/src/lib.rs",
    "endian": "bald-binary-read/src/endian.rs",
}


def catalog():
    with CATALOG.open(newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t", quoting=csv.QUOTE_NONE))
    if [r.get("case") for r in rows] != CASES:
        raise ValueError("missing, duplicate or unexpected WebAssembly mutation")
    for row in rows:
        if (set(row) != {"case", "file", "before", "after", "clean", "mutant"}
                or not all(row.values()) or row["after"] == row["before"]
                or row["clean"] == row["mutant"]):
            raise ValueError(f"invalid WebAssembly mutation {row}")
    return rows


def item(source, signature):
    if source.count("\n" + signature) != 1:
        raise ValueError(f"missing or ambiguous Rust item {signature}")
    start = source.index("\n" + signature) + 1
    end = "\n" + signature[:len(signature) - len(signature.lstrip())] + "}"
    return source[start:source.index(end, start) + len(end)] + "\n"


def section(source, start, end):
    if source.count(start) != 1 or source.count(end) != 1:
        raise ValueError(f"missing or ambiguous Rust section {start} ... {end}")
    return source[source.index(start):source.index(end, source.index(start))]


def project(edit=None):
    def read(label):
        source = (CRATES / FILES[label]).read_text()
        if edit and edit["file"] == label:
            if source.count(edit["before"]) != 1:
                raise ValueError(f"missing or ambiguous expression in {label} for {edit['case']}")
            source = source.replace(edit["before"], edit["after"])
        return source

    # Keep the original cutover and all three map queries. The two
    # adapters give Charon concrete roots for the private search and
    # its caller without also extracting the rest of the linker.
    # Other Layout methods, such as patch_offsets, call the linker.
    reframe = read("reframe")
    offsets = section(reframe, "use std::collections::BTreeMap;", "impl Layout {")
    offsets += "impl Layout {\n" + item(reframe, "    pub fn offset(") + "\n"
    offsets += section(reframe, "    #[inline(always)]\n    fn field(", "struct Input<'a>")
    offsets += """pub fn offset(m: &Layout, at: OldOffset) -> Option<NewOffset> { m.offset(at) }
pub fn select(sections: &[Section], at: OldOffset) -> Option<&Section> { large_section(sections,at) }
"""

    indices = read("claims")
    queries = section(indices, "pub struct ClaimedRange", "#[derive(Clone, Copy)]\npub enum SegmentPlacement")
    queries += section(indices, "#[derive(Default)]\npub struct Claimed(", "#[test]\nfn distinct_claims")
    queries += """
pub fn empty() -> Claimed { Claimed::default() }
pub fn preceding(index: &Claimed, bound: u64) -> Option<u64> { index.preceding_end(bound) }
"""

    fields = read("width")
    obj = read("object")
    reuse = read("patch")
    # Start from the two public entry points. Keep the production byte
    # order, encodings, widths and per-record validation intact.
    patch = "pub mod endian {\n" + read("endian") + "\n}\nuse endian::{Le,ByteOrder};\n"
    patch += item(fields, "pub enum RelocEncoding {") + item(fields, "impl RelocEncoding {")
    patch += item(obj, "pub struct Reloc {")
    start = obj.index("    pub fn width_for(")
    patch += "impl Reloc {\n" + obj[start:obj.index("\n    }", start) + 6] + "\n}\n"
    for name in ("encode", "decode"):
        patch += item(reuse, f"pub(super) fn {name}(").replace("pub(super)", "pub", 1)
    return {"claims": queries, "patch": patch, "reframe": offsets}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--case", choices=CASES)
    args = parser.parse_args()
    clean = project()
    if not args.case and not args.check:
        for name, source in clean.items():
            Path(f"{name}.rs").write_text(source)
        return
    for row in catalog():
        if args.case and row["case"] != args.case:
            continue
        changed = {name: s for name, s in project(row).items() if clean[name] != s}
        if len(changed) != 1:
            raise ValueError(f"edit {row['case']} must affect exactly one extracted crate")
        if not args.check:
            name, source = next(iter(changed.items()))
            Path(f"{name}.rs").write_text(source)
            print(name)


if __name__ == "__main__":
    main()
