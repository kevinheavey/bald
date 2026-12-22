"""Packed input bytes around an unaligned address and a short final group."""

from link_arch_audit import audit_damage
from link_arch_cross import program
from link_arch_tools import assemble
from link_reference_tools import at, require, run


def literals(args):
    targets = run(args.clang, "--print-targets")
    # The pointer spans two groups. Both neighbors contain ordinary
    # bytes, and complete groups on either side set bit 63.
    before = bytes.fromhex("12 34 56 78 fe dc ba ff 90 00 23")
    after = bytes.fromhex("80 00 11 22 33 44 55 66 77 88 99 aa bb cc dd ee ff 00 10 20 30 40 50 60")
    for target, machine, entry in [
        ("aarch64", 183, "mov w0,#42; mov x8,#93; svc #0"),
        ("riscv64", 243, "li a0,42; li a7,93; ecall"),
        ("loongarch64", 258, "addi.d $a0,$zero,42; addi.d $a7,$zero,93; syscall 0"),
        ("ppc64le", 21, "li 3,42; li 0,1; sc"),
    ]:
        if target not in targets:
            print(f"Skipping {target} literals with this Clang")
            continue
        prefix = {21: ".abiversion 2", 243: ".option norelax"}.get(machine, "")
        obj = assemble(args.clang, target, "literals", f"""
            {prefix}
            .globl _start, blob
            _start: {entry}
            .p2align 3
            blob:
            .byte {",".join(map(str, before))}
            .quad _start
            .byte {",".join(map(str, after))}
        """)
        data, labels = program(args, target, machine, target+"-literals", [obj])
        pos = at(data, labels["blob"])
        expected = before + labels["_start"].to_bytes(8, "little") + after
        require(data[pos:pos+len(expected)] == expected, target)
        audit_damage(args.ref, [obj], data, [pos+i for i in (0, 7, 10, 11, 18, 19, 31, 42)])
    print("Packed literals, unaligned addresses and partial tails passed")
