"""Use one symbol table with ordinary, escaped, absolute and COMMON indices."""

from pathlib import Path
import struct

from link_arch_cross import program
from link_arch_tools import assemble
from link_reference_static import symbol_position
from link_reference_tools import require, run


def extended(args):
    targets = run(args.clang, "--print-targets")
    padding = "".join(f'.section .pad{i},"",%progbits\n' for i in range(65536))
    for target, machine, entry, body in [
        ("aarch64", 183, "bl answer; mov x8,#93; svc #0", "mov w0,#42; ret"),
        ("riscv64", 243, "call answer; li a7,93; ecall", "li a0,42; ret"),
        ("loongarch64", 258, "bl answer; addi.d $a7,$zero,93; syscall 0",
         "addi.d $a0,$zero,42; jr $ra"),
        ("ppc64le", 21, "bl answer; nop; li 0,1; sc", "li 3,42; blr"),
    ]:
        if target not in targets:
            print(f"Skipping {target} extended indices with this Clang")
            continue
        abi = ".abiversion 2\n" if machine == 21 else ""
        # Keep address evidence for the stripped audits, including the BSS allocation.
        start = assemble(args.clang, target, "index-main", abi + f"""
            .globl _start
            _start: {entry}
            .p2align 3
            .quad tentative
            .quad fixed
        """)
        for label, prefix in [("small", ""), ("extended", padding)]:
            obj = assemble(args.clang, target, "index-value", abi + prefix + f"""
                .section .text.answer,"ax",%progbits
                .globl fixed, answer
                .set fixed,13
                .comm tentative,4,4
                answer: {body}
            """)
            count, = struct.unpack_from("<H", Path(obj).read_bytes(), 60)
            require((count == 0) == bool(prefix), (target, label, count))
            if not prefix:
                # The direct LCOMMON tag belongs to x86-64 only.
                data = bytearray(Path(obj).read_bytes())
                struct.pack_into("<H", data, symbol_position(data, "tentative")+6, 0xff02)
                bad = Path(target+"-lcommon.o")
                bad.write_bytes(data)
                run(args.ref, "-o", "bad-lcommon", bad, start,
                    failure="unsupported reserved symbol index")
                require(not Path("bad-lcommon").exists(), target)
            name = target + "-" + label + "-indices"
            _, labels = program(args, target, machine, name, [obj, start])
            require(labels["fixed"] == 13 and labels["answer"] != labels["_start"] and
                    labels["tentative"] > 0 and labels["tentative"] % 4 == 0, labels)
        print(f"{target} extended indices, absolute and COMMON symbols passed")
