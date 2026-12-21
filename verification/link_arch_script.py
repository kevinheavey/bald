"""Use script-defined addresses and generated data from both static instruction backends."""

from pathlib import Path
import shutil
import struct

from link_arch_tools import assemble, execute, run
from link_reference_tools import at, require, symbols


def script_data(args):
    script = Path("words.ld")
    script.write_text("""
    SECTIONS {
        . = 0x480000;
        .text : { *(.text) }
        . = ALIGN(4096);
        .payload : {
            KEEP(*(.data))
            answer = .;
            LONG(42) QUAD(answer) SHORT(0x1234) BYTE(0x56)
            QUAD(ADDR(.arena)) LONG(SIZEOF(.arena))
        }
        .arena 0x500000 (NOLOAD) : { PROVIDE(area = .); . = . + 1M; }
    }
    """)
    for target, flags, body in [
        ("aarch64", [], """
            adrp x1, answer
            add x1, x1, :lo12:answer
            ldr w0, [x1]
            adrp x2, area
            ldr w2, [x2, :lo12:area]
            add w0, w0, w2
            mov w8, #93
            svc #0
        """),
        ("riscv64", ["-march=rv64i", "-mabi=lp64"], """
            .option norelax
            lui a1, %hi(answer)
            lw a0, %lo(answer)(a1)
            lui a2, %hi(area)
            lw a2, %lo(area)(a2)
            add a0, a0, a2
            li a7, 93
            ecall
        """),
    ]:
        name = target + "-words"
        obj = assemble(args.clang, target, name, ".globl _start\n_start:" + body + """
            .data
            .globl sample
            sample: .long 1
        """, *flags)
        inputs = ["--no-relax", "--gc-sections", "-T", script, obj]
        qemu = shutil.which("qemu-" + target)
        for i, tool in enumerate([args.ref, args.bald, args.lld]):
            if not tool:
                continue
            path = Path(name + str(i))
            run(tool, "-o", path, *inputs)
            if i == 0:
                run(args.ref, "--check", path, *inputs)
            if qemu:
                execute(qemu, path, 42)
            data = path.read_bytes()
            table = symbols(path)
            require(table["area"][0] == 0x500000 and len(data) < 1 << 20,
                    (target, tool, "sparse reservation"))
            addr = table["answer"][0]
            require(addr == 0x481004, (target, addr))
            require(struct.unpack_from("<IQHB", data, at(data, addr)) == (42, addr, 0x1234, 0x56),
                    (target, tool, "script words"))
            require(struct.unpack_from("<QI", data, at(data, addr+15)) == (0x500000, 1 << 20),
                    (target, tool, "later reservation"))
            for mode in ["--audit", "--audit-stripped"]:
                run(args.ref, mode, path, *inputs)
            changed = bytearray(data)
            changed[at(data, addr+13)] ^= 1
            Path("bad-word").write_bytes(changed)
            for mode in ["--audit", "--audit-stripped"]:
                run(args.ref, mode, "bad-word", *inputs, failure="observed bytes")
    print("AArch64 and RV64 script-defined references and data commands passed")
