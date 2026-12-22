"""Call prioritized preinit, init and fini arrays in a rebased x86-64 image."""

import argparse
from contextlib import chdir
from pathlib import Path
import shutil
import struct
import tempfile

from link_pic import at_bias, damage, decode_relr, link, named_sections, section
from link_pic_rela import records
from link_reference_tools import assemble, at, require, run


def callbacks():
    # Supply labels at the first entry of each array. The priority-200
    # compiler contribution is retained by the array, with no direct edge
    # from _start. Call fini in reverse order.
    return assemble("start", """
        .globl _start,pre,first,finish,state,begin,twice,increment
        _start:
            call *pre(%rip)
            call *first(%rip)
            call *first+8(%rip)
            call *first+16(%rip)
            call *finish+8(%rip)
            call *finish(%rip)
            mov state(%rip),%edi
            mov $60,%eax
            syscall
        .section .text.steps,"ax"
        begin: movl $1,state(%rip); ret
        twice: shll $1,state(%rip); ret
        increment: incl state(%rip); ret
        .data
        state: .long 0
        .section .preinit_array,"aw",@preinit_array
        pre: .quad begin
        .section .init_array,"aw",@init_array
        .quad twice
        .section .init_array.101,"aw",@init_array
        first: .quad twice
        .section .fini_array,"aw",@fini_array
        .quad increment
        .section .fini_array.00101,"aw",@fini_array
        finish: .quad twice
    """)


def pointers(data, syms):
    words = {}
    for name, kind, label, names in [
        (".preinit_array", 16, "pre", ["begin"]),
        (".init_array", 14, "first", ["twice", "middle", "twice"]),
        (".fini_array", 15, "finish", ["twice", "increment"]),
    ]:
        [row] = named_sections(data, name)
        addr, pos, size = section(data, name)
        require(struct.unpack_from("<I", data, row+4)[0] == kind and
                struct.unpack_from("<QQ", data, row+48) == (8, 8), (name, "wrong header"))
        require(addr == syms[label][0] and pos == at(data, addr) and size == 8*len(names),
                (name, "wrong extent"))
        words.update((addr+8*i, syms[target][0]) for i, target in enumerate(names))
    return words


def exercise(ref, others, start, cc):
    run(cc, "-c", "-O2", "-ffreestanding", "-fPIC", "-ffunction-sections",
        "-fno-asynchronous-unwind-tables", "-fcf-protection=none", "-x", "c", "-",
        "-o", "middle.o", source="""
        extern int state;
        __attribute__((constructor(200))) void middle(void) { state += 8; }
    """)
    inputs = ["--gc-sections", "middle.o", start]
    link(ref, cc, ["--no-relax", *inputs], 42, others)
    for relax, pack in [("--no-relax", "pack-relative-relocs"),
                        ("--relax", "nopack-relative-relocs")]:
        args = ["-static-pie", relax, "-z", pack, *inputs]
        data, syms = link(ref, cc + relax, args, 42)
        words = pointers(data, syms)
        if list(named_sections(data, ".got")):
            got, _, size = section(data, ".got")
            require(size == 8, "unexpected GOT size")
            words[got] = syms["state"][0]
        else:
            require(relax == "--relax", "missing constructor slot")
        for addr, value in words.items():
            require(struct.unpack_from("<Q", data, at(data, addr))[0] == value, (addr, value))
        if pack == "pack-relative-relocs":
            require(decode_relr(data) == sorted(words), "unexpected array RELR sites")
        else:
            require(records(data) == sorted((a, 8, v) for a, v in words.items()), "bad array RELA")
        damage(ref, args, data, at(data, syms["first"][0])+8, at(data, syms["finish"][0]))
        for bias in (-0x200000, 0x2000000000):
            at_bias(data, bias)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    args = parser.parse_args()
    ref = args.ref.resolve()
    others = ["ld.bfd"] + ([args.bald.resolve()] if args.bald else [])
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        start = callbacks()
        for cc in ["gcc", "clang"]:
            if cc == "gcc" or shutil.which(cc):
                exercise(ref, others, start, cc)
        bad = assemble("short", """
            .section .init_array,"aw",@init_array
            .globl truncated
            truncated: .long 0
        """)
        run(ref, "-o", "bad", "-static-pie", start, bad, failure="unsupported allocated")
    print("Static PIE prioritized constructor and destructor pointers passed")


if __name__ == "__main__":
    main()
