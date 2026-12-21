"""Recover anonymous PT_NOTE contributions alongside x86-64 GOT uses."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import tempfile

from link_pic import at_bias, damage, decode_relr, link, section, without_tables
from link_reference_notes import ABI, CET, EXTRA, WIDGET, inspect
from link_reference_tools import assemble, execute, require, run


def records(data):
    # The two .note.widget contributions share one section, with three
    # records between them. The GNU property has a separate PT_NOTE.
    abi = struct.pack("<III4s4I", 4, 16, 1, b"GNU", 0, 3, 2, 0)
    first = struct.pack("<III4sI", 4, 4, 125, b"BAL", 0x12345678)
    rest = struct.pack("<III8s4sIII", 5, 3, 101, b"NAME", bytes([10, 11, 12]), 0, 0, 2)
    inspect(data, ".note.ABI-tag", abi)
    section(data, ".note.gnu.property")
    return inspect(data, ".note.widget", first+rest)


def audit(ref, path, args):
    data = path.read_bytes()
    ph, sh, pos = records(data)
    stripped = Path("stripped")
    stripped.write_bytes(without_tables(data))
    run(ref, "--audit", path, *args)
    run(ref, "--audit-stripped", stripped, *args)
    bad = Path("bad-note")
    for field, reason in [(ph+4, "invalid read-only PT_NOTE"), (pos+16, "missing mapped note")]:
        changed = bytearray(data)
        changed[field] ^= 1
        bad.write_bytes(changed)
        run(ref, "--audit", bad, *args, failure=reason)
        bad.write_bytes(without_tables(changed))
        run(ref, "--audit-stripped", bad, *args, failure=reason)
    # Only the named audit consults the section directory.
    changed = bytearray(data)
    struct.pack_into("<I", changed, sh+4, 1)
    bad.write_bytes(changed)
    run(ref, "--audit", bad, *args, failure="invalid note section")
    run(ref, "--audit-stripped", bad, *args)


def exercise(ref, others):
    obj = assemble("entry", """
        .globl _start
        _start: mov value@GOTPCREL(%rip),%rcx
                mov value@GOTPCREL(%rip),%rdx
                mov (%rcx),%edi
                add (%rdx),%edi
                mov $60,%eax
                syscall
        .data
        .globl value
        value: .long 21
    """ + ABI + WIDGET + CET)
    extra = assemble("extra", EXTRA + CET)
    args = ["--no-relax", "--gc-sections", obj, extra]
    link(ref, "fixed", args, 42)
    audit(ref, Path("fixed"), args)
    pie = ["-static-pie", *args]
    data, _ = link(ref, "pie", pie, 42)
    got, _, size = section(data, ".got")
    require(size == 8 and decode_relr(data) == [got], "unexpected notes in the relative manifest")
    ph, sh, pos = records(data)
    damage(ref, pie, data, ph+4, sh+4, pos+16)
    for bias in (-0x200000, 0x2000000000):
        at_bias(data, bias)
    for tool in others:
        path = Path(Path(tool).name + "-output")
        run(tool, "-o", path, "-static", *args)
        execute(path, 42)
        audit(ref, path, args)
        run(tool, "-o", path, "-static", "-pie", "--no-dynamic-linker",
            "-z", "pack-relative-relocs", *args)
        audit(ref, path, pie)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    options = parser.parse_args()
    linker = options.ref.resolve()
    producers = ["ld.bfd"] + ([options.bald.resolve()] if options.bald else [])
    with tempfile.TemporaryDirectory() as root, chdir(root):
        exercise(linker, producers)
    print("GOT and static PIE audits checked coalesced notes with and without section headers")
