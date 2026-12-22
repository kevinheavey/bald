"""SHF_MERGE constant entries with identical placeholders but different addresses."""

from pathlib import Path
import shutil
import struct

from link_reference_sections import stripped
from link_reference_static import images
from link_reference_tools import assemble, at, execute, require, run, symbols


def check_relocated_constants(ref, producers):
    start = assemble("relocated-start", """
        .globl _start
        _start:
            mov first_pointer(%rip),%rcx
            mov (%rcx),%edi
            mov second_pointer(%rip),%rcx
            add (%rcx),%edi
            mov $60,%eax
            syscall
        .data
        .globl values
        values: .long 17,25
    """)
    pieces = []
    for name, offset in [("first", 0), ("second", 4)]:
        pieces.append(assemble("relocated-"+name, f"""
            .section .rodata.{name},"aM",@progbits,8
            .p2align 3
            .globl {name}_pointer
            {name}_pointer: .quad values+{offset}
        """))
    run("ar", "rcs", "pointers.a", *pieces)
    for case, inputs in [("regular", [start, *pieces]),
                         ("archive", ["--gc-sections", start, "pointers.a"])]:
        outputs = images(ref, producers, "relocated-"+case, inputs, 42)
        if shutil.which("ld.lld"):
            path = Path("lld-relocated-"+case)
            run("ld.lld", "-static", "-o", path, *inputs)
            execute(path, 42)
            run(ref, "--audit", path, *inputs)
            outputs.append(("ld.lld", path))
        for tool, path in outputs:
            stripped(ref, path, inputs)
            syms = symbols(path)
            data = path.read_bytes()
            base = syms["values"][0]
            first, second = [at(data, syms[n+"_pointer"][0]) for n in ("first", "second")]
            require(struct.unpack_from("<Q", data, first)[0] == base and
                    struct.unpack_from("<Q", data, second)[0] == base+4, (path, first, second))
            stale = bytearray(data)
            stale[second:second+8] = stale[first:first+8]
            Path("wrong-pointer").write_bytes(stale)
            run(ref, "--audit", "wrong-pointer", *inputs, failure="observed bytes")
            run(ref, "--audit-stripped", "wrong-pointer", *inputs, failure="observed bytes")
            if tool == ref:
                run(ref, "--check", "wrong-pointer", *inputs, failure="image does not satisfy")

    # A relocation can change a string terminator. Raw bytes cannot
    # establish its entity boundaries until the final address is known.
    broken = assemble("relocated-string", """
        .section .rodata.names,"aMS",@progbits,1
        .globl first_pointer, second_pointer
        first_pointer: .quad values
        second_pointer: .quad values+4
    """)
    # Such a section is copied whole.
    for tool, path in images(ref, producers, "pointer-strings", [start, broken], 42):
        data = path.read_bytes()
        syms = symbols(path)
        base = syms["values"][0]
        fields = [struct.unpack_from("<Q", data, at(data, syms[n+"_pointer"][0]))[0] for n in ("first", "second")]
        require(fields == [base, base+4], (path, fields, base))
    print("Relocated mergeable constants, GC and archive extraction passed")
