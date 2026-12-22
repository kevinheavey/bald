"""Audit SHF_LINK_ORDER records whose owner is reached through the GOT."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import tempfile

from link_pic import at_bias, damage, decode_relr, link, section
from link_reference_link_order import table
from link_reference_tools import assemble, execute, require, run


def records(data):
    row, _, pos, size = table(data, "rows", ["payload"])
    require(size == 4 and struct.unpack_from("<I", data, pos)[0] == 17, "dead record survived GC")
    return row, pos


def audit(ref, path, args):
    run(ref, "--audit", path, *args)
    data = path.read_bytes()
    row, _ = records(data)
    # A correct displacement, GOT word and record cannot compensate for
    # an incorrect association in the section directory.
    for field, value in [(row+40, 0), (row+8, 2)]:
        bad = bytearray(data)
        struct.pack_into("<I", bad, field, value)
        Path("broken").write_bytes(bad)
        run(ref, "--audit", "broken", *args, failure="link-order")


def exercise(ref, others, labeled):
    # With no labels on the payload or the record, a direct edge or the
    # word at the shared slot must locate the owner before table recovery.
    name = "named" if labeled else "anonymous"
    obj = assemble(name, f"""
        .globl _start
        _start: mov payload@GOTPCREL(%rip),%rax
                mov payload@GOTPCREL(%rip),%rcx
                mov (%rax),%edi
                add (%rcx),%edi
                mov $60,%eax
                syscall
        .section payload,"aw",@progbits
        {'.globl answer; answer:' if labeled else ''}
                .long 21
        .section rows,"ao",@progbits,payload
        {'.globl record; record:' if labeled else ''}
                .long 17
        .section .text.dead,"ax",@progbits
        .globl dead
        dead:   mov missing@GOTPCREL(%rip),%rax
                ret
        .section rows,"ao",@progbits,dead
                .long 99
    """)
    args = ["--no-relax", "--gc-sections", obj]
    run(ref, "-o", "dangling", "-u", "dead", *args, failure="unresolved symbol")
    require(not Path("dangling").exists(), "unresolved live GOT use produced an image")
    for mode in ("--no-relax", "--relax"):
        path = Path(name + mode)
        opts = [mode, "--gc-sections", obj]
        link(ref, path.name, opts, 42)
        audit(ref, path, opts)
    pie = ["-static-pie", *args]
    data, _ = link(ref, name + "-pie", pie, 42)
    row, off = records(data)
    got, pos, n = section(data, ".got")
    require(n == 8 and decode_relr(data) == [got], "wrong live slot set")
    damage(ref, pie, data, pos, row+40, off)
    for bias in (-0x200000, 0x2000000000):
        at_bias(data, bias)
    for tool in others:
        path = Path(name + "-" + Path(tool).name)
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
        for named in (True, False):
            exercise(linker, producers, named)
    print("Fixed and PIE GOT audits checked named and anonymous link-order records")
