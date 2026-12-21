"""Sharing of read-only mergeable ELF strings and fixed-width constants."""

from pathlib import Path
import struct

from link_reference_static import symbol_position
from link_reference_tools import assemble, at, execute, require, run, symbols


def literal_input(index, word):
    return assemble(f"literal-{index}", f"""
        .section .rodata.str1.1,"aMS",@progbits,1
        .global word{index}
        word{index}: .asciz "{word}"
        .section .rodata.cst4,"aM",@progbits,4
        .balign 4
        .global value{index}
        value{index}: .long 42
    """)


def section_row(data, name):
    index, = struct.unpack_from("<H", data, symbol_position(data, name)+6)
    start, = struct.unpack_from("<Q", data, 40)
    return start+index*64


def reject_damage(ref, path, inputs):
    names = symbols(path)
    blob = bytearray(path.read_bytes())
    for name in ["word1", "word2", "value1", "_start"]:
        broken = blob.copy()
        broken[at(blob, names[name][0])] ^= 1
        Path("damaged-pool").write_bytes(broken)
        for mode in ["--audit", "--audit-stripped"]:
            run(ref, mode, "damaged-pool", *inputs, failure="observed bytes")
    # Change only the last object's copy of a shared value. Every
    # original use and literal must be checked even when it has no
    # separate physical bytes. A stride of two still divides its size.
    src = bytearray(Path(inputs[-1]).read_bytes())
    row = section_row(src, "value3")
    pos, = struct.unpack_from("<Q", src, row+24)
    for offset, fmt, new in [(pos, "B", 43), (row+56, "Q", 2), (row+8, "Q", 2)]:
        bad = src.copy()
        struct.pack_into("<"+fmt, bad, offset, new)
        Path("changed-constant.o").write_bytes(bad)
        for mode in ["--audit", "--audit-stripped"]:
            run(ref, mode, path, *inputs[:-1], "changed-constant.o", failure="observed bytes")


def check_sharing(ref, producers):
    main = assemble("use-literals", """
        .globl _start
        _start: lea word1(%rip),%rdx
                lea word2(%rip),%rax
                lea word3(%rip),%rcx
                mov value1(%rip),%edi
                add value2(%rip),%edi
                sub value3(%rip),%edi
                mov $60,%eax; syscall
    """)
    files = [literal_input(i, text) for i, text in enumerate(["hello", "lo", "hello"], 1)]
    inputs = [main, *files]
    for i, tool in enumerate(producers):
        mode = [] if tool == "ld.bfd" else ["--no-incremental"]
        path = Path(f"pool-{i}")
        run(tool, *mode, "-static", "--build-id=none", "-O1", "-o", path, *inputs)
        execute(path, 42)
        names = symbols(path)
        require(names["value1"] == names["value2"] == names["value3"], (tool, "constants"))
        require(names["word1"] == names["word3"], (tool, "identical strings"))
        if tool == "ld.bfd":
            require(names["word1"][0]+3 == names["word2"][0], "expected GNU suffix merging")
        run(ref, "--audit", path, *inputs)
        run("strip", "--strip-all", "-o", "shared-stripped", path)
        run(ref, "--audit-stripped", "shared-stripped", *inputs)
        reject_damage(ref, path, inputs)
        if tool != "ld.bfd":
            run(tool, *mode, "-static", "--build-id=none", "-O0", "-o", "disjoint", *inputs)
            names = symbols("disjoint")
            require(names["value1"] != names["value2"], "expected separate copies at -O0")
            run(ref, "--audit", "disjoint", *inputs)
    print("Lean static ELF: pooled constants, duplicate strings and suffix audits passed")
