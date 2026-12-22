"""Startup code can request linker-defined symbols through the GOT."""

from pathlib import Path
import struct

from link_reference_sections import stripped
from link_reference_static import images, symbol_position
from link_reference_tools import assemble, at, execute, require, run


def probe():
    run("as", "--64", "-mrelax-relocations=no", "-o", "startup-got.o", source="""
        .globl _start, boundary_load
        .weak _DYNAMIC
        .hidden _DYNAMIC
        .weak __init_array_start, __init_array_end
        .weak __fini_array_start, __fini_array_end
        _start:
            xor %ecx,%ecx
            or _DYNAMIC@GOTPCREL(%rip), %rcx
            lea _DYNAMIC(%rip), %rax
            or %rcx, %rax
            jne failed
        boundary_load:
            add __init_array_start@GOTPCREL(%rip), %rax
            test %rax, %rax
            je failed
            cmp __init_array_end@GOTPCREL(%rip), %rax
            jne failed
            xor %edx,%edx
            add __fini_array_start@GOTPCREL(%rip), %rdx
            cmp __fini_array_end@GOTPCREL(%rip), %rdx
            jne failed
            mov $42, %edi
            jmp done
        failed:
            mov $1, %edi
        done:
            mov $60,%eax
            syscall
        .section .note.GNU-stack,"",@progbits
    """)
    return "startup-got.o"


def check_got_bounds(ref, producers):
    startup = probe()
    args = ["--gc-sections", startup]
    outputs = images(ref, producers, "startup-got", args, 42, bfd_flags=("--no-relax",))
    for tool, path in outputs:
        stripped(ref, path, args)
        data = path.read_bytes()
        code, = struct.unpack_from("<Q", data, symbol_position(data, "boundary_load")+8)
        field = at(data, code)+3
        disp, = struct.unpack_from("<i", data, field)
        slot = at(data, code+7+disp)
        cursor = symbol_position(data, "__init_array_start")+8
        require(data[cursor:cursor+8] == data[slot:slot+8], path)
        for pos in (slot, field):
            bad = bytearray(data)
            bad[pos] ^= 1
            Path("wrong-startup").write_bytes(bad)
            # BFD uses the writable load for empty arrays. On failure the
            # full audit reports the first attempted anchor (code).
            reason = "stale linker-defined symbol" if tool == "ld.bfd" else "GOT references"
            run(ref, "--audit", "wrong-startup", *args, failure=reason)
            stripped(ref, "wrong-startup", args, failure="GOT references")
            if tool == ref:
                run(ref, "--check", "wrong-startup", *args, failure="image does not satisfy")
        bad = bytearray(data)
        bad[cursor] ^= 1
        Path("wrong-startup").write_bytes(bad)
        run(ref, "--audit", "wrong-startup", *args, failure="stale linker-defined symbol")
        stripped(ref, "wrong-startup", args)

    # A regular definition takes precedence even when the address is
    # read directly in one instruction and through the GOT in another.
    definition = assemble("supplied-dynamic", ".globl _DYNAMIC; _DYNAMIC = 5")
    run(ref, "-o", "present-dynamic", *args, definition)
    run(ref, "--audit", "present-dynamic", *args, definition)
    execute(Path("present-dynamic"), 1)
    run(ref, "--repair", "present-dynamic", "-o", "absent-dynamic", *args)
    require(Path("absent-dynamic").read_bytes() == outputs[0][1].read_bytes(), args)
    for extra in (["-u", "_DYNAMIC"], ["-static-pie"]):
        run(ref, "-o", "bad-startup", *extra, *args, failure="unresolved symbol")
        require(not Path("bad-startup").exists(), extra)

    # _end must include the newly allocated slots.
    run("as", "--64", "-mrelax-relocations=no", "-o", "got-limits.o", source="""
        .globl _start
        _start:
            xor %ecx,%ecx
            or __ehdr_start@GOTPCREL(%rip),%rcx
            cmp _end@GOTPCREL(%rip),%rcx
            setb %dil
            movzbl %dil,%edi
            add $41,%edi
            mov $60,%eax
            syscall
        .section .note.GNU-stack,"",@progbits
    """)
    for _, path in images(ref, producers, "got-limits", ["got-limits.o"], 42):
        stripped(ref, path, ["got-limits.o"])
    print("Static GOT probes for _DYNAMIC, empty callback arrays, __ehdr_start and _end passed")
