#!/usr/bin/env python3
"""Extract the lazy archive scanner, its byte reader and slice bounds checks."""

import argparse
import csv
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CRATES = ROOT / "crates"
CATALOG = ROOT / "scripts/wasm-width-aeneas-mutations.tsv"
CASES = ["X120", "X120.defined", "X120.imports", "X120.clang", "X120.feature", "X120.linking"]


def catalog():
    with CATALOG.open(newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t", quoting=csv.QUOTE_NONE))
    if [row.get("case") for row in rows] != CASES:
        raise ValueError("missing, duplicate or unexpected archive width mutation")
    for row in rows:
        if (set(row) != {"case", "file", "before", "after", "clean", "mutant"}
                or not all(row.values()) or row["file"] != "width"
                or row["before"] == row["after"] or row["clean"] == row["mutant"]):
            raise ValueError(f"invalid archive width mutation {row}")
    return rows


def item(source, signature, indent=""):
    start = "\n" + indent + signature
    if source.count(start) != 1:
        raise ValueError(f"missing or ambiguous declaration {signature}")
    i = source.index(start) + 1
    end = "\n" + indent + "}\n"
    return source[i:source.index(end, i) + len(end)]


def project(edit=None):
    reader = (CRATES / "bald-wasm-binary/src/binary.rs").read_text()
    binary = (CRATES / "bald-binary-read/src/lib.rs").read_text()
    archive = (CRATES / "bald-wasm-archive/src/archive.rs").read_text()

    # Only success is claimed. Erase anyhow diagnostics, and fail the
    # Aeneas computation on paths outside the one-byte import grammar.
    # In particular an unmodelled read never returns success or a dummy value.
    text = """type Result<T> = core::result::Result<T, ()>;
macro_rules! bail { ($($tokens:tt)*) => { panic!() }; }
mod bald_wasm_value_types {
    pub fn read_global(_: &mut super::Reader<'_>) -> super::Result<()> { panic!() }
}
mod bald_wasm_types { pub mod table_type {
    pub struct TableType;
    impl TableType {
        pub fn read(_: &mut crate::Reader<'_>) -> crate::Result<Self> { panic!() }
    }
}}
mod bald_binary_read {
"""
    text += item(binary, "pub fn range_end(") + item(binary, "pub fn slice(") + "}\n"
    text += item(reader, "pub struct Reader<'a> {") + "impl<'a> Reader<'a> {\n"
    for method in ["new", "take", "byte", "u32", "blob"]:
        text += item(reader, f"pub fn {method}(", "    ")
    diagnostic = '.context("truncated WebAssembly input or offset overflow")?'
    if text.count(diagnostic) != 1:
        raise ValueError("check the Reader::take error conversion")
    text = text.replace(diagnostic, ".ok_or(())?")
    text += "    fn u32_multibyte(&mut self) -> Result<u32> { panic!() }\n}\n"
    text += item(archive, "struct MemberWidth {")
    text += item(archive, "impl MemberWidth {")
    text += '#[expect(unused_variables, reason = "bail! erases the formatted import kind")]\n'
    text += item(archive, "fn imported_memory64(")
    if edit:
        if text.count(edit["before"]) != 1:
            raise ValueError(f"stale archive width mutation {edit['case']}")
        text = text.replace(edit["before"], edit["after"])
    # A single entry point keeps all three production methods in the
    # translation. The proofs call these methods individually.
    return text + """
pub fn width(expected: Option<bool>, id: u8, data: &[u8], name: &str, features: &[u8])
    -> Result<(bool, bool)>
{
    let mut check = MemberWidth { expected, memory64: false };
    check.section(id, data)?;
    check.custom(name, features)?;
    Ok((check.memory64, check.matches()))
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
                raise ValueError(f"ineffective archive width mutation {row['case']}")
    else:
        edit = next((row for row in rows if row["case"] == args.case), None)
        Path("width.rs").write_text(project(edit))


if __name__ == "__main__":
    main()
