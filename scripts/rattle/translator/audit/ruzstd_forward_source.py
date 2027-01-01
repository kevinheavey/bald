"""In-place forward field contracts for the selected ruzstd FSE reader."""
from pathlib import Path
import re

import inflate_check
from ruzstd_bits_source import MODULE as REVERSE, append
from section_source import checked, once

CASE = Path(__file__).with_name("ruzstd_forward")
MODULE = CASE / "forward"
FILE = "src/bit_io/bit_reader.rs"
DIGEST = "70c712516017b1cbaeaa0dd8997f62b3f9f39744345082b616c5ed2470c61f2f"
PREFIX = "bit_io-bit_reader-"
STD = '#[cfg(feature = "std")]\n'
ROOT = """#![no_std]
extern crate std;
extern crate alloc;
mod input;
pub use input::{BitReader, GetBitsError};
"""


def annotate(raw, prefix):
    # Rattle's .rt dialect only handles cfg(test). The std feature is
    # checked in the release graph and the full Error impl remains.
    active = once(raw, STD, "")
    code = active
    for group in (MODULE / "Contracts.rt.in").read_text().strip().split("\n\n"):
        name, contract = group.split("\n", 1)
        name = name.removeprefix("// ")
        head, = re.findall(r"^    pub fn " + name + r"\(.*\).*\{$", code, re.M)
        contract = contract.replace("types.GetBitsError.", f"types.{prefix}GetBitsError.")
        code = once(code, head, head[:-2] + "\n" + contract + "\n    {")
    stripped, n = re.subn(r"\n        total_if .*?^    \{", " {", code, flags=re.M | re.S)
    if stripped != active or n != 5:
        raise ValueError("forward reader changed")
    return "#![dialect(Rust)]\n" + code


def shared():
    # The same division and low-bit lemmas serve both directions.
    proof = (REVERSE / "proofs/Lib.antt").read_text()
    return proof[proof.index("positive : "):proof.index("scale : ")].rstrip()


def claims(path, crate, prefix, helpers):
    text = path.read_text().replace("Rattle.forward.", f"Rattle.{crate}.")
    text = text.replace("impl-BitReader-s-", prefix + "impl-BitReader-s-")
    if path.name == "Lib.antt":
        text = once(text, "-- Shared arithmetic", helpers)
    return text


def stage(root, folder):
    code = annotate(checked(folder / FILE, DIGEST), "input-")
    path = inflate_check.library(root, MODULE, code, edition=2018)
    path.rename(path.with_name("input.rt"))
    path.with_suffix(".rs").write_text(ROOT)
    rule = path.parent.parent / "BUILD.bazel"
    cfg = 'crate_edition="2018",'
    rule.write_text(once(rule.read_text(), cfg, cfg + ' crate_features=["default","hash","std"],'))
    for file in (MODULE / "proofs").glob("*.antt"):
        (path.parent.parent / "proofs" / file.name).write_text(claims(file, "forward", "input-", shared()))
    inflate_check.client(root, "check", CASE / "client.rs", (MODULE.name,))


def install(library):
    """Run after the history and reverse-reader projections."""
    path = library / FILE
    code = annotate(checked(path, DIGEST), PREFIX)
    path.with_suffix(".rt").write_text(code)
    path.unlink()
    append(library / "specs/Lib.antt", (MODULE / "specs/Lib.antt").read_text())
    for file in (MODULE / "proofs").glob("*.antt"):
        dest = library / "proofs" / file.name
        if file.name == "Lib.antt" and shared() not in dest.read_text():
            raise ValueError("reverse proof expected in the full decoder")
        text = claims(file, "ruzstd", PREFIX, "")
        start = "from Prim.Native.Nat use" if file.name == "Lib.antt" else "from Rattle.ruzstd.specs use"
        append(dest, text[text.index(start):])
