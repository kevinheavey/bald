"""A fixed executable can discover callback and user ranges via GOT slots."""

from pathlib import Path
import struct

from link_reference_sections import stripped
from link_reference_static import images, symbol_position
from link_reference_tools import assemble, at, require, run, symbols


def start_object():
    run("as", "--64", "-mrelax-relocations=no", "-o", "array-got.o", source="""
        .globl _start
        .weak __init_array_start, __init_array_end
        .weak __fini_array_start, __fini_array_end
        _start:
            xor %r12d,%r12d
            or __init_array_start@GOTPCREL(%rip),%r12
            xor %r13d,%r13d
            or __init_array_end@GOTPCREL(%rip),%r13
            sub %r12,%r13
            cmp $16,%r13
            jne failed
            xor %edi,%edi
            call *(%r12)
            call *8(%r12)
            xor %ecx,%ecx
            or __fini_array_end@GOTPCREL(%rip),%rcx
            sub __fini_array_start@GOTPCREL(%rip),%rcx
            cmp $8,%rcx
            jne failed
            jmp done
        failed:
            mov $1,%edi
        done:
            mov $60,%eax
            syscall
        .section .note.GNU-stack,"",@progbits
    """)
    return "array-got.o"


def callbacks(ref, producers):
    start = start_object()
    first = assemble("early", """
        .section .text.early,"ax",@progbits
        .globl early
        early: mov $4,%edi; ret
        .section .init_array.00103,"aw",@init_array
        .p2align 3
        .quad early
    """)
    other = assemble("late", """
        .section .text.late,"ax",@progbits
        .globl late
        late: imul $10,%edi,%edi; add $2,%edi; ret
        .section .init_array.00300,"aw",@init_array
        .p2align 3
        .quad late
        .section .fini_array,"aw",@fini_array
        .p2align 3
        .quad late
    """)
    run("ar", "rcs", "callbacks.a", first)
    args = ["--gc-sections", start, other, "-u", "early", "callbacks.a"]
    for tool, path in images(ref, producers, "array-got", args, 42):
        stripped(ref, path, args)
        data = path.read_bytes()
        names = symbols(path)
        begin = names["__init_array_start"][0]
        require(names["__init_array_end"][0] == begin+16, path)
        offset = at(data, begin)
        require(struct.unpack_from("<QQ", data, offset) == (names["early"][0], names["late"][0]), path)
        for pos in (offset, offset+8, at(data, names["__fini_array_start"][0])):
            bad = bytearray(data)
            bad[pos] ^= 1
            Path("broken-array-got").write_bytes(bad)
            run(ref, "--audit", "broken-array-got", *args, failure="GOT references")
            stripped(ref, "broken-array-got", args, failure="GOT references")
            if tool == ref:
                run(ref, "--check", "broken-array-got", *args, failure="image does not satisfy")
        bad = bytearray(data)
        bad[symbol_position(data, "__init_array_end")+8] ^= 8
        Path("broken-array-got").write_bytes(bad)
        run(ref, "--audit", "broken-array-got", *args, failure="stale linker-defined symbol")
        stripped(ref, "broken-array-got", args)


def tables(ref, producers):
    run("as", "--64", "-mrelax-relocations=no", "-o", "named-got.o", source="""
        .globl _start
        _start:
            xor %ecx,%ecx
            or __start_hooks@GOTPCREL(%rip),%rcx
            xor %edx,%edx
            or __stop_hooks@GOTPCREL(%rip),%rdx
            mov (%rcx),%edi
            add -4(%rdx),%edi
            mov $60,%eax
            syscall
        .section .note.GNU-stack,"",@progbits
    """)
    first = assemble("hook-a", '.section hooks,"a",@progbits; .long 30')
    last = assemble("hook-b", '.section hooks,"a",@progbits; .long 12')
    args = ["--gc-sections", "named-got.o", first, last]
    copies = images(ref, producers, "named-got", args, 42)
    for _, path in copies:
        stripped(ref, path, args)
        data = path.read_bytes()
        names = symbols(path)
        base = names["__start_hooks"][0]
        require(names["__stop_hooks"][0] == base+8, path)
        bad = bytearray(data)
        bad[at(data, base)+4] ^= 1
        Path("broken-named-got").write_bytes(bad)
        run(ref, "--audit", "broken-named-got", *args, failure="GOT references")
        stripped(ref, "broken-named-got", args, failure="GOT references")
    # An additional strong declaration in a dead section must not
    # retain its target, or introduce a visible assignment.
    dead = assemble("dead-table", """
        .section .text.dead,"ax",@progbits
        mov __start_unused@GOTPCREL(%rip),%rax
        .section unused,"a",@progbits
        .long 99
    """)
    run(ref, "-o", "dead-got", *args, dead)
    run(ref, "--audit", "dead-got", *args, dead)
    require("__start_unused" not in symbols("dead-got"), dead)
    run(ref, "--repair", "dead-got", "-o", "clean-got", *args)
    require(Path("clean-got").read_bytes() == copies[0][1].read_bytes(), args)


def check_got_arrays(ref, producers):
    callbacks(ref, producers)
    tables(ref, producers)
    print("Startup arrays, callback order, slot discovery and corruption controls passed")
