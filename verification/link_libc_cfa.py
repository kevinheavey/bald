"""Unwind through a real x86-64 assembly frame with three DWARF expressions."""

import argparse
from contextlib import chdir
from pathlib import Path
import tempfile

from link_dynamic import sections
from link_dynamic_objects import link
from link_libc import ARGS
from link_libc_throw import THROW, CATCH, compare, execute
from link_reference_tools import assemble, require, run


BRIDGE = """
.text
.globl raise_test
.type raise_test,@function
raise_test:
    .cfi_startproc
    push %rbp
    .cfi_def_cfa_offset 16
    .cfi_offset %rbp,-16
    mov %rsp,%rbp
    .cfi_def_cfa_register %rbp
    push %r13
    .cfi_offset %r13,-24
    sub $8,%rsp
    mov 8(%rbp),%r13
    .cfi_remember_state
    # CFA = rbp + 16. Restore rbp from the word at CFA - 16.
    .cfi_escape 15,2,0x76,16
    .cfi_escape 16,6,2,0x40,0x1c
    # The caller's RIP is the *value* held in r13.
    .cfi_escape 22,16,2,0x7d,0
    call inner@PLT
    .cfi_restore_state
    add $8,%rsp
    pop %r13
    .cfi_restore %r13
    pop %rbp
    .cfi_restore %rbp
    .cfi_def_cfa %rsp,8
    ret
    .cfi_endproc
.size raise_test,.-raise_test
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--clang", default="clang")
    args = parser.parse_args()
    ref = args.ref.resolve()
    bald = args.bald.resolve() if args.bald else None
    with tempfile.TemporaryDirectory() as root, chdir(root):
        if bald:
            Path("bin").mkdir()
            Path("bin/ld").symlink_to(bald)
        bridge = assemble("bridge", BRIDGE)
        for i, cc in enumerate(["g++", args.clang]):
            source = (THROW.replace("int raise_test", 'extern "C" int inner') +
                      CATCH.replace("int raise_test", 'extern "C" int raise_test'))
            run(cc, "-fPIE", "-O2", "-fno-omit-frame-pointer", "-ffunction-sections",
                "-x", "c++", "-c", "-", "-o", "caller.o", source=source)
            inputs = ["caller.o", bridge]
            options = [*ARGS, *inputs]
            out = Path(f"expr-{i}")
            expected = [57, 44, 42, 54]
            compare(ref, bald, out, options, inputs, expected)
            collected = out.with_suffix(".collected")
            link(ref, collected, ["--gc-sections", "-z", "pack-relative-relocs", *options])
            execute(collected, expected)
            data = out.read_bytes()
            start, size = sections(data)[".eh_frame"]
            for seq in [[15, 2, 0x76, 16], [16, 6, 2, 0x40, 0x1c], [22, 16, 2, 0x7d, 0]]:
                pos = data.find(bytes(seq), start, start+size)
                require(pos >= start, ("missing DWARF expression", seq))
                bad = bytearray(data)
                bad[pos+len(seq)-1] ^= 1
                Path("changed").write_bytes(bad)
                run(ref, "--check", "changed", *options, failure="uncaught exception")
    print("Native C++ unwinding through address, value and CFA expressions passed")


if __name__ == "__main__":
    main()
