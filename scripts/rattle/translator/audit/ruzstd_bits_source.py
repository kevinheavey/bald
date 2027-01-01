"""Attach conditional proofs to the selected reverse bit reader without replacing Rust statements."""
from pathlib import Path
import re
import shutil

import inflate_check
import ruzstd_claims
from section_source import checked, once

CASE = Path(__file__).with_name("ruzstd_bits")
MODULE = CASE / "reverse"
FILE = "src/bit_io/bit_reader_reverse.rs"
DIGEST = "3c6d8f687a482f706afd8cf6bd14ee1c9e63cfb3c14583b3f11d8cb25b00a313"
TARGET = '#![dialect(Rust)]\n#![targets("x86_64-linux")]\n'


def annotate(raw):
    original = raw
    contracts = (MODULE / "Contracts.rt.in").read_text()
    for group in contracts.strip().split("\n\n"):
        key, claims = group.split("\n", 1)
        key = key.removeprefix("// ")
        if key == "new":
            start, = re.findall(r"^    pub fn new\(.*\).*\{$", raw, re.M)
            raw = once(raw, start, "    #[total]\n" + start[:-2] + "\n" + claims + "\n    {")
        else:
            need, body = claims.split("        ensures", 1)
            state, limits = re.findall(r"requires \{ (.*) \}", need)
            raw = ruzstd_claims.contract(raw, key, state + " × " + limits, "        ensures" + body)
    stripped, count = re.subn(r"\n        (?:total_if|ensures) .*?^    \{", " {", raw, flags=re.M | re.S)
    if count != 8 or once(stripped, "    #[total]\n", "") != original:
        raise ValueError("contracts changed the reader")
    return raw


def plain(source):
    return checked(source / FILE, DIGEST).split("#[cfg(test)]")[0]


def code(source, *, rust=False):
    raw = plain(source)
    sweep = (CASE / "sweep.rs").read_text()
    if not rust:
        raw = TARGET + "ghost { from native.List use get_or };\n" + annotate(raw)
        signature, = re.findall(r"^pub fn sweep\(.*\).*\{$", sweep, re.M)
        sweep = once(sweep, signature, "#[total]\n" + signature[:-2] + "\n" + (CASE / "Sweep.rt.in").read_text() + "{")
    return raw + "\n" + sweep + "\n" + (CASE / "exercise.rs").read_text()


def append(path, text):
    first, before = path.read_text().split("\n\n", 1)
    second, after = text.split("\n\n", 1)
    path.write_text(first + "\n" + second + "\n\n" + before.rstrip() + "\n\n" + after)


def stage(root, source):
    inflate_check.library(root, MODULE, code(source), edition=2018)
    crate = root / MODULE.name
    append(crate / "proofs/Lib.antt", (CASE / "Sweep.antt.in").read_text())
    append(crate / "specs/Lib.antt", (CASE / "Answers.antt.in").read_text())
    shutil.copyfile(CASE / "Invariants.antt.in", crate / "proofs/Invariants.antt")
    inflate_check.client(root, "check", CASE / "client.rs", (MODULE.name,))


def install(library):
    """Keep the module, tests and existing history proofs in the full crate."""
    path = library / FILE
    annotated = annotate(checked(path, DIGEST))
    path.with_suffix(".rt").write_text('#![dialect(Rust)]\n' + annotated)
    path.unlink()
    spec = (MODULE / "specs/Lib.antt").read_text()
    proof = (MODULE / "proofs/Lib.antt").read_text()
    proof = proof[proof.index("from Prim.Native.Nat use"):]
    proof = proof.replace("Rattle.reverse.", "Rattle.ruzstd.")
    proof = proof.replace("impl-BitReaderReversed-", "bit_io-bit_reader_reverse-impl-BitReaderReversed-")
    append(library / "specs/Lib.antt", spec)
    append(library / "proofs/Lib.antt", proof)
