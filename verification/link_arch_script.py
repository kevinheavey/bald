"""Use script-defined addresses and generated data from both static instruction backends."""

from pathlib import Path
import shutil
import struct

from link_arch_tools import assemble, execute, run
from link_reference_tools import at, require, symbols


def script_data(args):
    check_words(args, False)
    check_words(args, True)
    check_words(args, True, front=True)
    check_words(args, False, relocated=True)
    check_words(args, True, relocated=True)
    print("AArch64 and RV64 script-defined references, data commands and PHDRS passed")


def check_words(args, declared, relocated=False, front=False):
    script = Path("words.ld")
    source = """
    PHDRS {
        meta PT_PHDR PHDRS FLAGS(4);
        boot PT_LOAD FILEHDR PHDRS FLAGS(5);
        heap PT_LOAD FLAGS(6);
        stack PT_GNU_STACK FLAGS(6);
    }
    SECTIONS {
        . = 0x480000;
        .text : { *(.text) } :boot
        . = ALIGN(4096);
        .payload : {
            KEEP(*(.data))
            answer = .;
            LONG(42) QUAD(answer) SHORT(0x1234) BYTE(0x56)
            QUAD(ADDR(.arena)) LONG(SIZEOF(.arena)) LONG(SIZEOF_HEADERS)
        } :heap
        .arena 0x500000 (NOLOAD) : { PROVIDE(area = .); . = . + 1M; } :heap
    }
    """
    entry = "boot" if declared else "_start"
    if declared:
        source = f"ENTRY({entry})\n" + source
    else:
        source = source[source.index("SECTIONS"):].replace(" :boot", "").replace(" :heap", "")
        source = source.replace(" LONG(SIZEOF_HEADERS)", "")
    if relocated:
        source = source.replace(".payload :", ".payload : AT(0x581000)")
        source = source.replace("(NOLOAD) :", "(NOLOAD) : AT(0x600000)")
        source = source.replace("LONG(42)", "LONG(LOADADDR(.payload) - 0x581000 + 42)")
    if front:
        source = source.replace("0x480000", "0x400000 + SIZEOF_HEADERS")
    script.write_text(source)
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
        name = target + ("-phdr-words" if declared else "-words")
        if relocated:
            name += "-rom"
        if front:
            name += "-front"
        obj = assemble(args.clang, target, name, f".globl {entry}\n{entry}:" + body + """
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
            require(addr == (0x401004 if front else 0x481004), (target, addr))
            require(struct.unpack_from("<IQHB", data, at(data, addr)) == (42, addr, 0x1234, 0x56),
                    (target, tool, "script words"))
            require(struct.unpack_from("<QI", data, at(data, addr+15)) == (0x500000, 1 << 20),
                    (target, tool, "later reservation"))
            if relocated:
                count = struct.unpack_from("<H", data, 56)[0]
                [load] = [p for p in range(64, 64+count*56, 56)
                          if struct.unpack_from("<II", data, p) == (1, 6)
                          and struct.unpack_from("<Q", data, p+16)[0] == 0x481000]
                require(struct.unpack_from("<Q", data, load+24)[0] == 0x581000,
                        (target, tool, "payload load address"))
                bad = bytearray(data)
                bad[load+24] ^= 1
                Path("bad-physical").write_bytes(bad)
                run(args.ref, "--audit-stripped", "bad-physical", *inputs, failure="uncaught exception")
            if declared:
                count = struct.unpack_from("<H", data, 56)[0]
                if front:
                    require(table[entry][0] == 0x400000+64+56*count, (target, tool, "header page"))
                require(struct.unpack_from("<I", data, at(data, addr+27))[0] == 64+56*count,
                        (target, tool, "declared table size"))
                if target == "riscv64" and count == 5:
                    offset = struct.unpack_from("<Q", data, 64+4*56+8)[0]
                    for pos in [64+4*56, 64+4*56+8, offset, offset+5, offset+12]:
                        broken = bytearray(data)
                        broken[pos] ^= 1
                        Path("bad-attributes").write_bytes(broken)
                        run(args.ref, "--audit-stripped", "bad-attributes", *inputs,
                            failure="invalid RISC-V attributes segment")
            for mode in ["--audit", "--audit-stripped"]:
                run(args.ref, mode, path, *inputs)
            changed = bytearray(data)
            changed[at(data, addr+13)] ^= 1
            Path("bad-word").write_bytes(changed)
            for mode in ["--audit", "--audit-stripped"]:
                run(args.ref, mode, "bad-word", *inputs, failure="observed bytes")
