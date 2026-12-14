#!/usr/bin/env python3
"""Present verbatim rustc block lines to the Lean kernel.

This checker does not use the path extractor. It selects whole bodies by
signature and supplies their executable lines as string literals. There is
no opcode translation, local renaming, substitution, or CFG traversal here.
"""

import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile


# Exact interface, allowing only rustc's source position for the impl.
PUSH = r"edit::<impl at crates/bald-elf-replace-relr/src/edit\.rs:\d+:\d+: \d+:\d+>::push"
PUT = r"<impl at crates/bald-elf-replace-elf/src/lib\.rs:\d+:\d+: \d+:\d+>::put"
CLOSURE = "(_1: &mut {closure@crates/bald-elf-replace-relr/src/lib.rs:146:47: 146:55}, _2: &Rela) -> bool"
BODIES = {
    "packCode": ("packable", "(_1: &Rela, _2: u32) -> bool"),
    "keepCode": ("retained", "(_1: u64, _2: &impl Fn(u64) -> bool) -> Option<u64>"),
    "routeCode": ("route", "(_1: &Rela, _2: u32, _3: &impl Fn(u64) -> Option<u64>) -> Option<Route<'_>>"),
    "predicateCode": ("without_table::{closure#0}", CLOSURE),
    "absentCode": ("without_table", "(_1: bool, _2: &[Rela], _3: u32) -> Option<&[Rela]>"),
    "putCode": (PUT, "(_1: &mut Writes, _2: u64, _3: Vec<u8>) -> ()"),
    "pushCode": (PUSH, "(_1: &mut EditPlan, _2: Route<'_>, _3: &mut Writes) -> ()"),
}


def check_fields():
    # rustc's textual MIR numbers fields. Reordering two fields of the
    # same type could otherwise leave valid-looking projection syntax.
    crates = Path(__file__).resolve().parents[1] / "crates"
    relr = crates / "bald-elf-replace-relr" / "src"
    elf = crates / "bald-elf-replace-elf" / "src"
    for path, declaration, fields in [
        (elf / "lib.rs", "pub struct Rela",
         "pub offset: u64, pub sym: u32, pub kind: u32, pub addend: i64,"),
        (elf / "lib.rs", "pub struct Writes",
         "copies: Vec<ImageCopy>, pub bytes: Vec<(u64, Vec<u8>)>,"),
        (relr / "lib.rs", "enum Route<'a>",
         "Packed { at: u64, record: &'a Rela }, Unpacked(&'a Rela),"),
        (relr / "edit.rs", "struct EditPlan",
         "places: Vec<u64>, other: Vec<Rela>, tags: Tags,"),
    ]:
        pattern = r"^" + re.escape(declaration) + r" \{\n(.*?)^\}$"
        matches = re.findall(pattern, path.read_text(), re.M | re.S)
        if len(matches) != 1 or " ".join(matches[0].split()) != fields:
            raise ValueError(f"changed field mapping for {declaration}")


def executable(source, name, signature):
    heads = list(re.finditer(r"^fn " + name + r"(?=\().*$", source, re.M))
    if len(heads) != 1 or not re.fullmatch("fn " + name + re.escape(signature + " {"), heads[0][0]):
        raise ValueError(f"missing, duplicated or changed MIR signature for {name}")
    start = heads[0].end()
    body = source[start:source.index("\n}\n", start)]
    lines = [line for line in body.split("\n") if line]
    # A statement between the declarations and bb0 must not be discarded.
    first = lines.index("    bb0: {")
    for line in lines[:first]:
        if not re.fullmatch(r" +(?:debug .+ => .+;|let (?:mut )?_\d+: .+;|scope \d+ \{|\})", line):
            raise ValueError(f"unexpected line before bb0 in {name}: {line}")
    return lines[first:]


def certificate(bodies):
    # Render is defined by the *same* Lean AST nodes that run evaluates.
    # The generated theorems have no hypotheses and use only reflexivity.
    lines = ["import RelrValidateEdit", "open Relr.Validate", "set_option maxRecDepth 6000"]
    for code, body in bodies.items():
        lines.append(f"theorem text_{code} : render {code} = {json.dumps(body)} := by rfl")
    return "\n".join(lines) + "\n"


def check(bodies, invalid=False):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "RelrText.lean"
        path.write_text(certificate(bodies))
        result = subprocess.run(["lean", "-DwarningAsError=true", str(path)],
                                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if invalid:
            # Each altered body has its own theorem. Reject compiler failures,
            # missing imports or resource limits masquerading as negative results.
            for line in range(4, 4 + len(bodies)):
                if result.returncode != 1 or not re.search(
                        rf"RelrText\.lean:{line}:\d+: error: The rfl tactic failed", result.stdout):
                    raise RuntimeError(f"expected kernel mismatch for line {line}\n{result.stdout}")
        elif result.returncode != 0:
            raise RuntimeError(f"rustc certificate check failed\n{result.stdout}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mir", type=Path, required=True)
    parser.add_argument("--elf", type=Path, required=True)
    parser.add_argument("--check", action="store_true", help="check the theorems (default prints them)")
    parser.add_argument("--mutations", action="store_true")
    args = parser.parse_args()
    check_fields()
    source = args.mir.read_text()
    elf = args.elf.read_text()
    bodies = {code: executable(elf if code == "putCode" else source, *spec) for code, spec in BODIES.items()}
    if args.check:
        check(bodies)
        count = sum(map(len, bodies.values()))
        print(f"Kernel-checked {len(bodies)} MIR bodies ({count} block lines including braces)")
    else:
        print(certificate(bodies), end="")
    if args.mutations:
        changes = {
            "packCode": ("BitAnd(move _8, const 1_u64)", "BitAnd(move _8, const 2_u64)"),
            "keepCode": ("Not(move _4)", "copy _4"),
            "routeCode": ("0: bb6, 1: bb7", "0: bb7, 1: bb6"),
            "predicateCode": ("move _3", "move _2"),
            "absentCode": ("0: bb2, otherwise: bb1", "0: bb1, otherwise: bb2"),
            "putCode": ("copy _2, move _9", "const 0_u64, move _9"),
            "pushCode": ("to_le_bytes", "to_be_bytes"),
        }
        invalid = {}
        for code, (before, after) in changes.items():
            body = "\n".join(bodies[code])
            if body.count(before) != 1:
                raise ValueError(f"mutation target lost for {code}")
            invalid[code] = body.replace(before, after).split("\n")
        check(invalid, invalid=True)
        print(f"Rejected {len(invalid)} independently mutated MIR bodies")


if __name__ == "__main__":
    main()
