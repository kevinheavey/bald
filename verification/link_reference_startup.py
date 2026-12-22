"""Static x86-64 fall-through fragments from the C startup files."""

from pathlib import Path
import struct

from link_reference_sections import stripped
from link_reference_static import images
from link_reference_tools import assemble, execute, named_sections, require, run, symbols


def fragments():
    start = assemble("hooks-start", """
        .globl _start
        _start: call trigger; call boot; call halt; mov $60,%eax; syscall
    """)
    head = assemble("hooks-head", """
        .section .init,"ax",@progbits
        .globl boot
        boot: xor %edi,%edi
        .section .fini,"ax",@progbits
        .globl halt
        halt: add $1,%edi
    """)
    # Neither tail has a symbol. The helper's only incoming edge
    # comes from the continuation of the first routine.
    tail = assemble("hooks-tail", """
        .section .text.trigger,"ax",@progbits
        .globl trigger
        trigger: ret
        .section .init,"ax",@progbits
        .p2align 4
        call helper; ret
        .section .text.helper,"ax",@progbits
        .globl helper
        helper: add $41,%edi; ret
        .section .fini,"ax",@progbits
        .p2align 4
        ret
    """)
    return start, head, tail


def corrupt(ref, path, inputs, lean):
    data = path.read_bytes()
    bad = Path("broken-startup")
    for name, length, end in [(".init", 2, 22), (".fini", 3, 17)]:
        row, = named_sections(data, name)
        address, start, size = struct.unpack_from("<3Q", data, row+16)
        require(address % 16 == 0 and size == end, (path, name, address, size))
        if lean:
            require(data[start+length:start+16] == bytes([0x90])*(16-length), (path, name))
        for pos in [start+length, start+15, start+size-1]:
            stale = bytearray(data)
            stale[pos] = 0xcc
            bad.write_bytes(stale)
            if lean:
                run(ref, "--check", bad, *inputs, failure="")
            run(ref, "--audit", bad, *inputs, failure="")
            stripped(ref, bad, inputs, failure="")
        wrong = bytearray(data)
        wrong[row+32] -= 1
        bad.write_bytes(wrong)
        run(ref, "--audit", bad, *inputs, failure="invalid startup section")


def split(ref, producers):
    start, head, tail = fragments()
    dormant = assemble("hooks-dormant", """
        .globl other
        other: ret
        .section .init,"ax",@progbits
        call missing
    """)
    decoy = assemble("hooks-decoy", """
        .section .init.extra,"ax",@progbits
        .globl not_a_hook
        not_a_hook: call missing
    """)
    run("ar", "rcsT", "hooks.a", dormant, tail)
    for tag, inputs in [
        ("direct", [start, head, tail]),
        ("archive", ["--gc-sections", start, head, decoy, "hooks.a"]),
        ("runtime", ["--gc-sections", "--eh-frame-hdr", start, head, tail]),
    ]:
        for tool, path in images(ref, producers, "hooks-"+tag, inputs, 42):
            stripped(ref, path, inputs)
            require(not {"other", "not_a_hook"}.intersection(symbols(path)), path)
            if tag == "archive":
                corrupt(ref, path, inputs, tool == ref)

    # With no caller, only the output section rows can anchor the routines.
    idle = assemble("hooks-idle", ".global _start\n_start: mov $60,%eax; mov $42,%edi; syscall")
    inputs = ["--gc-sections", idle, head, tail]
    for _, path in images(ref, producers, "hooks-idle", inputs, 42):
        require({"boot", "halt", "helper"} <= symbols(path).keys(), path)
        stripped(ref, path, inputs, failure="cannot locate")

    # Shrinking the prologue turns immediate bytes into executable padding.
    wide = assemble("hooks-wide", """
        .section .init,"ax",@progbits
        .globl boot
        boot: mov $0,%edi
        .section .fini,"ax",@progbits
        .globl halt
        halt: add $1,%edi
    """)
    run(ref, "-o", "hooks-old", start, wide, tail)
    run(ref, "--repair", "hooks-old", "-o", "hooks-fixed", start, head, tail)
    fixed = Path("hooks-fixed")
    require(fixed.read_bytes() == Path("static-hooks-direct-0").read_bytes(), "startup repair")
    execute(fixed, 42)


def installed(ref, producers):
    # crti.o starts each routine. The anonymous crtn.o fragments
    # restore the stack and return to the caller.
    entry = assemble("hooks-crt", """
        .globl _start, __gmon_start__
        _start: call _init; call _fini; mov $42,%edi; mov $60,%eax; syscall
        .type __gmon_start__,@function
        __gmon_start__: ret
    """)
    files = [run("gcc", "-print-file-name="+name).strip() for name in ["crti.o", "crtn.o"]]
    # GNU ld can relax the GOT load to a MOV immediate. Use a bound
    # symbol and the unrelaxed form for its cross-linker byte audit.
    inputs = ["--gc-sections", entry, *files]
    for tag, tools, args in [
        ("crt", [p for p in producers if p != "ld.bfd"], inputs),
        ("crt-got", producers, ["--no-relax", *inputs]),
    ]:
        for _, path in images(ref, tools, "hooks-"+tag, args, 42):
            stripped(ref, path, args)


def check_startup(ref, producers):
    split(ref, producers)
    installed(ref, producers)
    print("Split .init and .fini, fall-through padding, GC and installed C startup files passed")
