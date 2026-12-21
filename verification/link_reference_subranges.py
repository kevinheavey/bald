"""Overlapping read-only fragments and the boundaries of mergeable entries."""

from pathlib import Path
import struct

from link_reference_pooling import pooled
from link_reference_static import symbol_position
from link_reference_tools import assemble, at, execute, require, run, symbols


def constant(name, words, *, suffix=""):
    return assemble("array-"+name+suffix, f"""
        .section .rodata.cst4,"aM",@progbits,4
        .balign 4
        .globl {name}
        {name}: .long {words}
    """)


def overlapping(ref, producers):
    entry = assemble("array-use", """
        .globl _start
        _start: lea host(%rip),%rcx
                lea left(%rip),%rsi
                lea right(%rip),%rdx
                mov number(%rip),%edi
                mov $60,%eax; syscall
    """)
    inputs = [entry, constant("host", "3,42,6"), constant("left", "3,42"),
              constant("right", "42,6"), constant("number", "42")]
    outputs = [pooled(ref, "arrays", inputs)]
    for i, linker in enumerate(producers):
        mode = [] if linker == "ld.bfd" else ["--no-incremental"]
        path = Path(f"array-link-{i}")
        run(linker, *mode, "-O1", "-static", "--build-id=none", "-o", path, *inputs)
        execute(path, 42)
        run(ref, "--audit", path, *inputs)
        run(ref, "--audit-stripped", path, *inputs)
        outputs.append(path)
    # The right input overlaps both left and number. Neither
    # neighbour can justify ignoring a change to its first word.
    changed = constant("right", "41,6", suffix="-different")
    for path in outputs:
        names = symbols(path)
        base = names["host"][0]
        require(names["left"][0] == base and names["right"][0] == names["number"][0] == base+4,
                (path, names))
        data = path.read_bytes()
        require(struct.unpack_from("<3I", data, at(data, base)) == (3, 42, 6), path)
        for mode in ["--audit", "--audit-stripped"]:
            run(ref, mode, path, *inputs[:3], changed, inputs[4], failure="observed bytes")


def strings(ref):
    entry = assemble("use-string-array", """
        .globl _start
        _start: lea words(%rip),%rcx
                lea tail(%rip),%rdx
                mov $42,%edi; mov $60,%eax; syscall
    """)
    words = assemble("word-array", """
        .section .rodata.str1.1,"aMS",@progbits,1
        .globl words
        words: .asciz "hello","Lean"
    """)
    tail = assemble("interior-string", """
        .section .rodata.str1.1,"aMS",@progbits,1
        .globl tail
        tail: .asciz "lo"
    """)
    inputs = [entry, words, tail]
    path = pooled(ref, "string-array", inputs)
    run("ld.bfd", "-O1", "-static", "--build-id=none", "-o", "gnu-strings", *inputs)
    for output in [path, Path("gnu-strings")]:
        names = symbols(output)
        require(names["tail"][0] == names["words"][0]+3, (output, names))
        run(ref, "--audit", output, *inputs)
        run(ref, "--audit-stripped", output, *inputs)


def misaligned(ref):
    entry = assemble("byte-offset", """
        .globl _start, addresses
        _start: mov $42,%edi; mov $60,%eax; syscall
        addresses: .quad outer, inner
    """)
    # Both inputs have sh_addralign=1. Only sh_entsize prevents a
    # byte-for-byte match starting one byte inside the first constant.
    parts = [assemble(name, f"""
        .section .rodata.cst4,"aM",@progbits,4
        .globl {name}
        {name}: .byte {values}
    """) for name, values in [("outer", "0,1,2,3,4,5,6,7"), ("inner", "1,2,3,4")]]
    inputs = [entry, *parts]
    path = pooled(ref, "unaligned", inputs)
    names = symbols(path)
    target = names["outer"][0]+1
    require(names["inner"][0] != target, names)
    data = bytearray(path.read_bytes())
    struct.pack_into("<Q", data, at(data, names["addresses"][0])+8, target)
    struct.pack_into("<Q", data, symbol_position(data, "inner")+8, target)
    Path("not-an-entry").write_bytes(data)
    for mode in ["--audit", "--audit-stripped"]:
        run(ref, mode, "not-an-entry", *inputs, failure="observed bytes")


def check_subranges(ref, producers):
    overlapping(ref, producers)
    strings(ref)
    misaligned(ref)
    print("Interior strings, overlapping arrays and entry boundary checks passed")
