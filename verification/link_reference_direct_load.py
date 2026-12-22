"""GNU ld relaxes loads of defined symbols in fixed-address executables."""

from pathlib import Path
import struct

from link_reference_sections import stripped
from link_reference_static import images
from link_reference_tools import assemble, at, execute, require, run, symbols


def check_direct_load(ref, producers):
    answer = assemble("direct-answer", """
        .section .data.answer,"aw",@progbits
        .globl result
        result: .long 42
    """)
    run("ar", "rcs", "direct-values.a", answer)
    for hints in ("yes", "no"):
        obj = f"direct-entry-{hints}.o"
        run("as", "--64", "-mrelax-relocations="+hints, "-o", obj, source="""
            .globl _start
            _start:
                mov result@GOTPCREL(%rip),%r10
                mov result@GOTPCREL(%rip),%rcx
                mov (%r10),%edi
                add (%rcx),%edi
                shr %edi
                mov $60,%eax
                syscall
            .section .note.GNU-stack,"",@progbits
        """)
        args = ["--gc-sections", obj, "direct-values.a"]
        for _, path in images(ref, producers, "direct-load-"+hints, args, 42):
            stripped(ref, path, args)
        # Pin the two GNU encodings even if the system linker keeps a slot.
        indirect = Path("indirect-"+hints)
        run(ref, "-o", indirect, "--no-relax", *args)
        data = bytearray(indirect.read_bytes())
        names = symbols(indirect)
        base = names["_start"][0]
        pos = at(data, base)
        value = names["result"][0]
        for i, reg in enumerate((10, 1)):
            off = pos+7*i
            require(data[off+1] == 0x8b, "missing input load")
            if hints == "yes":
                data[off:off+7] = struct.pack("<BBBi", 0x48+reg//8, 0xc7, 0xc0+reg%8, value)
            else:
                data[off+1] = 0x8d
                struct.pack_into("<i", data, off+3, value-(base+7*(i+1)))
        direct = Path("direct-"+hints)
        direct.write_bytes(data)
        direct.chmod(0o700)
        execute(direct, 42)
        run(ref, "--audit", direct, *args)
        stripped(ref, direct, args)
        run(ref, "--audit", indirect, "--no-relax", *args)
        run(ref, "--audit", direct, "--no-relax", *args, failure="GOT references")
        stripped(ref, direct, ["--no-relax", *args], failure="cannot locate every PIC")
        for field in (0, 1, 2, 3, 6, 10):
            bad = data.copy()
            bad[pos+field] ^= 1
            Path("bad-direct-load").write_bytes(bad)
            run(ref, "--audit", "bad-direct-load", *args, failure="GOT references")
            stripped(ref, "bad-direct-load", args, failure="uncaught exception")
    callback_bounds(ref, producers)
    prefixes(ref, producers)
    print("Fixed-address GOT loads, GNU relaxations and changed registers or operands passed")


def callback_bounds(ref, producers):
    code = assemble("direct-init", """
        .global _start, initialize
        .weak missing_hook
        _start:
            mov __init_array_start@GOTPCREL(%rip),%r12
            mov __init_array_end@GOTPCREL(%rip),%rbp
            sub %r12,%rbp
            cmp $8,%rbp
            jne fail
            call *(%r12)
            jmp done
        fail: mov $1,%edi
        done: mov $60,%eax
            syscall
        .section .text.callback,"ax",@progbits
        initialize:
            mov missing_hook@GOTPCREL(%rip),%rax
            test %rax,%rax
            jne 1f
            mov $42,%edi
            ret
        1:  mov $1,%edi
            ret
    """)
    array = assemble("direct-callback", """
        .section .init_array,"aw",@init_array
        .p2align 3
        .quad initialize
    """)
    # Only the callback array leads to the weak load. LLD can keep it
    # indirect while using direct addresses for both range endpoints.
    inputs = ["--gc-sections", code, array]
    for _, path in images(ref, producers, "direct-callback", inputs, 42):
        stripped(ref, path, inputs)
        data = bytearray(path.read_bytes())
        name = symbols(path)
        require(name["__init_array_start"][0]+8 == name["__init_array_end"][0], path)
        for offset in (3, 10):
            bad = data.copy()
            bad[at(data, name["_start"][0]+offset)] ^= 8
            Path("bad-callback-bound").write_bytes(bad)
            run(ref, "--audit", "bad-callback-bound", *inputs, failure="uncaught exception")
            stripped(ref, "bad-callback-bound", inputs, failure="uncaught exception")


def prefixes(ref, producers):
    # The real musl __init_ssp branch happens to have displacement
    # 0x36. The following load has no segment override.
    obj = assemble("jump-before-got", """
        .globl _start
        _start:
            xor %edi,%edi
            jne skip
        1:  mov result@GOTPCREL(%rip),%r8
            mov (%r8),%edi
            mov $60,%eax
            syscall
            .fill 54-(.-1b),1,0x90
        skip: ud2
    """)
    inputs = [obj, "direct-values.a"]
    for _, path in images(ref, producers, "direct-jump", inputs, 42):
        data = path.read_bytes()
        pos = at(data, symbols(path)["_start"][0])
        require(data[pos+2:pos+4] == b"\x75\x36", "wrong short jump displacement")
        stripped(ref, path, inputs)

    # A segment base or address override can change the memory operand.
    # The immediate form cannot be justified by the REX.W bytes alone.
    for i, lead in enumerate(("0x64", "0x65", "0x67", "0x64,0x36", "0x65,0x2e")):
        entry = assemble("active-prefix", f"""
            .globl _start
            _start:
                .byte {lead}
                mov result@GOTPCREL(%rip),%r8
                ret
        """)
        inputs = [entry, "direct-values.a"]
        path = Path(f"active-prefix-{i}")
        run(ref, "-o", path, *inputs)
        run(ref, "--check", path, *inputs)
        data = bytearray(path.read_bytes())
        name = symbols(path)
        pos = at(data, name["_start"][0]) + len(lead.split(","))
        require(data[pos+1] == 0x8b, "prefix must retain the load")
        data[pos:pos+7] = struct.pack("<BBBi", 0x49, 0xc7, 0xc0, name["result"][0])
        Path("lost-base").write_bytes(data)
        run(ref, "--audit", "lost-base", *inputs, failure="GOT references")
        stripped(ref, "lost-base", inputs, failure="uncaught exception")
