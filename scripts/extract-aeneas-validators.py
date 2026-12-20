#!/usr/bin/env python3
"""Project the ELF validators, optionally mutating one production expression."""

import argparse
import csv
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "crates/bald-validate-history/src"
CATALOG = ROOT / "scripts/validator-aeneas-mutations.tsv"
CASES = [f"X{i}" for i in (*range(28, 37), *range(133, 139))]


def catalog():
    with CATALOG.open(newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t", quoting=csv.QUOTE_NONE))
    if [r.get("case") for r in rows] != CASES:
        raise ValueError("missing, duplicate or unexpected validator mutation")
    for row in rows:
        if (set(row) != {"case", "file", "before", "after", "clean", "mutant"}
                or not all(row.values()) or row["after"] == row["before"]
                or row["clean"] == row["mutant"]):
            raise ValueError(f"invalid validator mutation {row}")
    return rows


def item(source, signature):
    """Top-level structs and functions end at the next unindented closing brace."""
    if source.count("\n" + signature) != 1:
        raise ValueError(f"missing or ambiguous Rust item {signature}")
    start = source.index("\n" + signature) + 1
    return source[start:source.index("\n}", start) + 2] + "\n"


def project(edit=None):
    elf = (ROOT / "crates/bald-validate-elf/src/lib.rs").read_text()

    got = ROOT / "crates/bald-validate-got/src"

    def read(file):
        paths = {"fields.rs": got, "hash.rs": ROOT / "crates/bald-validate-elf/src"}
        path = paths.get(file, SRC)
        source = (path / file).read_text()
        if edit and edit["file"] == file:
            if source.count(edit["before"]) != 1:
                raise ValueError(f"stale or ambiguous edit for {edit['case']}")
            source = source.replace(edit["before"], edit["after"])
        return source

    def module(label, code):
        return f"pub mod {label} {{\n{code}}}\n"

    # Keep the actual signature and control flow of each check. For TLS
    # only geometry is read. Drop the two unused borrows (name and data)
    # and replace the three static error messages by distinct codes.
    section = item(elf, "pub struct Section<")
    tls_source = read("tls.rs")
    tls = item(tls_source, "fn outside(") + item(tls_source, "fn preserved(")
    tls = tls.replace("Section<'_>", "Section").replace("Result<(), &'static str>", "Result<(), u8>")
    for code, text in enumerate(("invalid moved TLS mapping", "TLS range outside writable load",
                                 "unexplained bytes outside moved TLS template")):
        if tls.count(f'"{text}"') != 1:
            raise ValueError(f"missing or ambiguous diagnostic {text}")
        tls = tls.replace(f'"{text}"', f"{code}u8")
    coords = "pub struct Section {\n" + "".join(
        line for line in section.splitlines(True) if line.strip() in
        {"pub addr: u64,", "pub offset: u64,", "pub size: u64,"}
    ) + "}\n"

    relr = read("relr.rs")
    ranges = item(elf, "pub struct Segment {") + coords
    ranges += module("relr", "use super::Segment;\n" +
                     "".join(item(relr, f"fn {name}(") for name in ("tail", "admit", "checked_tail")))
    ranges += module("tls", "use super::{Section, Segment}; use std::ops::Range;\n" + tls)
    unwind = read("unwind.rs")
    ranges += module("unwind", "use std::ops::Range;\n" + item(unwind, "fn gap("))

    # Both name and data slices are relevant here, so retain every field.
    sections = section + module("unwind", "use super::Section; use std::ops::Range;\n"
                               + item(unwind, "fn explained(") + item(unwind, "fn seen("))
    data = read("data.rs").split("#[test]", 1)[0].replace("use bald_validate_elf::", "use super::")
    sections += module("data", data)

    functions = read("forward.rs")
    calls = item(elf, "pub struct Rela {") + module("forward", "use super::Rela;\n"
            + item(functions, "pub enum JumpError {") + item(functions, "pub fn checked_jump<")
            + item(functions, "pub fn route("))
    # Resolve the width dispatch through the same GOT and TLS classifiers.
    x86 = (ROOT / "crates/bald-validate-x86/src/lib.rs").read_text()
    paired = (got / "tls.rs").read_text()
    fields = read("fields.rs")

    def constants(source):
        return "".join(line for line in source.splitlines(True)
                       if line.startswith(("const ", "pub const ")) and ": u32 = " in line)

    operands = module("instruction", constants(x86) + item(x86, "pub fn is_got(")
                      + item(x86, "pub fn is_gottpoff("))
    operands += item((got / "lib.rs").read_text(), "pub fn is_got(")
    operands += module("tls", constants(paired) + item(paired, "pub fn paired("))
    operands += module("fields", "use std::ops::Range;\n" + constants(fields)
                       + item(fields, "pub fn width(") + item(fields, "fn decode(")
                       + item(fields, "fn spans("))
    return {
        "history": ranges, "sections": sections, "calls": calls,
        "operands": operands, "buckets": read("hash.rs"),
    }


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
