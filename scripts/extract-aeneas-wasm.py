#!/usr/bin/env python3
"""Project WebAssembly section, layout and wire operations from production Rust."""

import argparse
import csv
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CRATES = ROOT / "crates"
CATALOG = ROOT / "scripts/wasm-aeneas-mutations.tsv"
CASES = ["X83", "X84", "X85", "PaddedCode", "PaddedData", "RoomStep",
         "X95", "X96", "X145", "ExactFit", "WAS6",
         "UlebPair", "UlebFinal", "CommandLocal", "CommandTarget", "CommandDispatch",
         "MemoryFlags", "MemoryMaximum", "MemoryExponent"]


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
    return source[start:source.index("\n}", start) + 2] + "\n"


def line(source, signature):
    result, = [s for s in source.splitlines(True) if s.startswith(signature)]
    return result


def module(name, body):
    return f"pub mod {name} {{\n{body}}}\n"


def project(edit=None):
    def read(label, path):
        source = (CRATES / path).read_text()
        if edit and edit["file"] == label:
            if source.count(edit["before"]) != 1:
                raise ValueError(f"missing or ambiguous expression in {path} for {edit['case']}")
            source = source.replace(edit["before"], edit["after"])
        return source

    room = read("room", "bald-wasm-room/src/lib.rs")
    memory = read("memory", "bald-wasm-memory-layout/src/lib.rs")
    common = read("common", "bald-wasm-memory-layout/src/common.rs")
    select = read("select", "bald-wasm-select/src/select.rs")
    arith = read("arith", "bald-arithmetic/src/lib.rs")

    names = "".join(item(room, sig) for sig in (
        "pub struct Section {", "pub fn uleb(", "pub fn custom_name(", "fn take_name<",
        "pub fn padded(", "fn push_padded<"))
    extent = line(room, "pub const NAME:") + line(room, "pub const FRAMING:")
    extent += "".join(item(room, sig) for sig in (
        "fn code_span(", "pub fn code_room(", "fn checked_span(", "pub fn published_data_end(",
        "pub struct DataExtent {", "impl DataExtent {"))

    alignment = "#[derive(Clone,Copy)]\n" + line(arith, "pub struct Pow2Alignment(") + "\n"
    alignment += item(arith, "impl Pow2Alignment {") + item(arith, "pub const fn checked_align_up_pow2(")
    powers = module("bald_arithmetic", alignment)
    powers += module("bald_wasm_select", module("select",
                     "use crate::bald_arithmetic;\n" + item(select, "pub fn checked_align(")))
    powers += item(memory, "struct Stack {") + item(memory, "impl Stack {")
    powers += line(memory, "struct AlignmentPower(")
    allocation = line(common, "pub(super) struct Allocation<") + item(common, "impl Allocation<'_> {")
    powers += allocation.replace("pub(super) ", "")
    # Specialize only the iterator parameter, as in the original array
    # harnesses. Keep the mutation and error arms in place, including
    # writes made before the checked addition.
    place = item(common, "fn place_allocations<'a>")
    iterator = "impl Iterator<Item = &'a mut (u64, u64)>"
    if place.count(iterator) != 1:
        raise ValueError("missing common allocation iterator")
    powers += place.replace(iterator, "std::slice::IterMut<'a, (u64, u64)>")
    powers += """
fn visit(slots: &mut [(u64, u64)], end: &mut u64) -> Result<(), &'static str> {
    place_allocations(slots.iter_mut(), end)
}
"""
    # Retain the real memory fields, enum equality and accessors. The
    # theorem quantifies over every MemoryType, including all results of
    # successful validation, without reimplementing the policy that built it.
    policy = read("policy", "bald-wasm-memory-policy/src/lib.rs")
    binary = read("binary", "bald-wasm-binary/src/binary.rs")
    writer = read("writer", "bald-binary-write/src/lib.rs")
    command = read("command", "bald-wasm-image-layout/src/layout.rs")
    types = ""
    for sig in ("pub enum PageSize {", "pub struct MemoryType {", "enum Growth {"):
        decl = item(policy, sig)
        derive = policy[:policy.index(decl)].rstrip().splitlines()[-1]
        if not derive.startswith("#[derive("):
            raise ValueError(f"missing derives for {sig}")
        types += derive + "\n" + decl
    wire = module("bald_wasm_memory_policy", types + item(policy, "impl MemoryType {"))
    wire += module("bald_binary_write", item(writer, "pub fn write_uleb128("))
    wire += item(binary, "pub fn uint(") + item(binary, "pub fn memory_type(")
    wire += item(command, "fn wrapper_body(")
    return {"names": names, "extent": extent, "memory": powers, "wire": wire}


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
