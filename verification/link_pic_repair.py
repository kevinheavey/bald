"""Replay x86-64 GOT and static PIE edits through the sparse writer."""

from contextlib import chdir
from pathlib import Path
import struct
import sys
import tempfile

from link_pic import at_bias, decode_relr, section
from link_reference import named_sections
from link_reference_tools import assemble, execute, require, symbols
from link_repair_cli import History


def replay(h):
    entry = assemble("start", """
        .globl _start
        _start: mov value@GOTPCREL(%rip),%rax
                mov value@GOTPCREL(%rip),%rcx
                cmp %rax,%rcx
                jne .Lbad
                cmp %rax,aligned(%rip)
                jne .Lbad
                cmp %rax,odd(%rip)
                jne .Lbad
                mov (%rax),%edi
                mov $60,%eax
                syscall
        .Lbad:  ud2
        .data
        .balign 8
        .globl aligned
        aligned: .quad value
                 .byte 91
        odd:     .quad value
    """)
    weak = assemble("weak", ".data; .weak value; value: .long 7")
    strong = assemble("strong", ".data; .globl value; value: .long 42")
    fixed = ["--gc-sections", "--no-relax", entry, weak]
    execute(h.edit(fixed), 7)
    fixed.append(strong)
    execute(h.edit(fixed), 42)

    mixed = ["-static-pie", *fixed]
    out = h.edit(mixed)
    execute(out, 42)
    data = out.read_bytes()
    got, pos, size = section(data, ".got")
    syms = symbols(out)
    require(size == 8 and struct.unpack_from("<Q", data, pos)[0] == syms["value"][0],
            "stale shared slot")
    require(decode_relr(data) == sorted([got, syms["aligned"][0]]), "stale packed sites")
    require(section(data, ".rela.dyn")[2] == 24, "missing odd site")
    at_bias(data, -0x200000)
    at_bias(data, 0x2000000000)

    # Repair several stale cells without relying on the old directory.
    damaged = bytearray(data)
    for name in [".pic.start", ".relr.dyn", ".rela.dyn", ".got", ".dynamic", ".text",
                 ".dynstr", ".dynsym", ".hash"]:
        damaged[section(data, name)[1]] ^= 1
    damaged[0] = 0
    h.prior.write_bytes(damaged)
    execute(h.edit(mixed), 42)
    h.prior.write_bytes(data + b"old tail")
    execute(h.edit(mixed, same=True), 42)

    explicit = [*mixed, "-z", "nopack-relative-relocs"]
    data = h.edit(explicit).read_bytes()
    require(not list(named_sections(data, ".relr.dyn")) and section(data, ".rela.dyn")[2] == 72,
            "stale relocation format")
    at_bias(data, 0x40000000)
    relaxed = [*mixed, "--relax"]
    data = h.edit(relaxed).read_bytes()
    require(not list(named_sections(data, ".got")) and len(decode_relr(data)) == 1,
            "relaxed image kept a stale slot")
    at_bias(data, 0x40000000)
    bad = assemble("narrow", ".data; .long value")
    h.reject(["-static-pie", entry, strong, bad], "absolute 32-bit address")
    h.reject(["-static-pie", entry], "unresolved symbol")
    execute(h.edit(relaxed, same=True), 42)
    execute(h.edit(fixed), 42)
    execute(h.edit(fixed, same=True), 42)


if __name__ == "__main__":
    ref = Path(sys.argv[1]).resolve(strict=True)
    with tempfile.TemporaryDirectory() as root, chdir(root):
        history = History(ref)
        replay(history)
        history.report("GOT and static PIE images")
