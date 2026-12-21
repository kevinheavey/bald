"""Read compact ADR pairs from loads and test when a GOT slot can disappear."""

from pathlib import Path
import shutil
import struct

from link_arch_audit import audit_damage, stripped
from link_arch_got import got_section, got_target
from link_arch_tools import assemble, execute, reference, signed, word
from link_reference_tools import at, require, run, symbol_table_header


def adr_target(image, pc, rd):
    require(word(image, pc) == 0xd503201f, "missing NOP")
    w = word(image, pc+4)
    require(w & 0x9f00001f == 0x10000000+rd, "wrong ADR register")
    return pc + 4 + signed((w >> 5 & 0x7ffff)*4 + (w >> 29 & 3), 21)


def section_names(image):
    _, rows = symbol_table_header(image)
    names = rows[struct.unpack_from("<H", image, 62)[0]]
    first, = struct.unpack_from("<Q", image, names+24)
    for r in rows:
        i = first + struct.unpack_from("<I", image, r)[0]
        yield image[i:image.index(0, i)]


def pairs(args):
    qemu = shutil.which("qemu-aarch64")

    def obj(name, source):
        return assemble(args.clang, "aarch64", "adr-" + name, source)

    plain = obj("plain", """
.globl _start
_start:
    adrp x2,value
    add x2,x2,:lo12:value
    ldr w0,[x2]
    mov x8,93
    svc #0
""")
    pic = obj("pic", """
.globl _start
_start:
    adrp x2,:got:value
    ldr x2,[x2,:got_lo12:value]
    ldr w0,[x2]
    mov x8,93
    svc #0
""")
    mixed = obj("mixed", """
.globl _start
.weak absent
_start:
    adrp x2,:got:value
    ldr x2,[x2,:got_lo12:value]
    adrp x3,:got:absent
    ldr x3,[x3,:got_lo12:absent]
    ldr w0,[x2]
    add x0,x0,x3
    mov x8,93
    svc #0
""")
    data = obj("data", ".data\n.globl value\nvalue: .word 42")
    for label, source in [("plain", plain), ("pic", pic), ("mixed", mixed)]:
        args_in = ["--gc-sections", source, data]
        path = "pair-" + label
        image, syms = reference(args.ref, path, 183, args_in)
        pc = syms["_start"]
        require(adr_target(image, pc, 2) == syms["value"], "wrong compact destination")
        if source == mixed:
            got, size = got_section(image)
            require(size == 8 and got_target(image, 183, pc+8) == got and
                    image[at(image, got):at(image, got)+8] == bytes(8), "weak slot")
        else:
            require(b".got" not in section_names(image), "unused static GOT")
        run(args.ref, "--audit", path, "--no-relax", *args_in, failure="uncaught exception")
        direct = ["--relax", "--no-relax", *args_in]
        unopt, old = reference(args.ref, path+"-long", 183, direct)
        require(word(unopt, old["_start"]) & 0x9f00001f == 0x90000002, "lost ADRP")
        if source != plain:
            require(got_section(unopt)[1] == (16 if source == mixed else 8), "missing GOT")
        for name, tool in [("ref", args.ref), ("bald", args.bald), ("lld", args.lld)]:
            if not tool:
                continue
            sample = path
            if name != "ref":
                sample = path + "." + name
                run(tool, "-static", "-o", sample, *args_in)
            run(args.ref, "--audit", sample, *args_in)
            raw = Path(sample).read_bytes()
            Path("pair-stripped").write_bytes(stripped(raw))
            run(args.ref, "--audit-stripped", "pair-stripped", *args_in)
            entry, = struct.unpack_from("<Q", raw, 24)
            audit_damage(args.ref, args_in, raw, [at(raw, entry), at(raw, entry+4)+1])
            if qemu:
                execute(qemu, sample, 42)

    # ADR uses the PC of the second word, including at both signed edges.
    for delta in [-1048577, -1048576, 1048575, 1048576]:
        value = 0x401004+delta
        for source in [plain, pic]:
            path = f"adr-bound-{delta}-{source}"
            image, syms = reference(args.ref, path, 183, [source, f"--defsym=value={value}"])
            pc = syms["_start"]
            require(pc == 0x401000 and b".got" not in section_names(image), "direct reference")
            if -1048576 <= delta < 1048576:
                require(adr_target(image, pc, 2) == value, "ADR signed edge")
            else:
                require(word(image, pc) & 0x9f00001f == 0x90000002 and
                        word(image, pc+4) == 0x91000042 + (value % 4096)*1024, "direct ADRP/ADD")
    # A distant symbol can still be reached through a nearby absolute slot.
    raw, sym = reference(args.ref, "adr-fallback", 183, [pic, "--defsym=value=0x1000000000"])
    table, size = got_section(raw)
    require(size == 8 and got_target(raw, 183, sym["_start"]) == table and
            struct.unpack_from("<Q", raw, at(raw, table))[0] == 1 << 36, "GOT fallback")

    for n, second in enumerate([".globl low\nlow: add x2,x2,:lo12:value",
                                "add x3,x2,:lo12:value", "add x2,x2,:lo12:value+4",
                                "nop\nadd x2,x2,:lo12:value"]):
        start = obj("guard", ".globl _start\n_start: adrp x2,value\n" + second)
        image, syms = reference(args.ref, f"adr-guard-{n}", 183, [start, data])
        require(word(image, syms["_start"]) & 0x9f00001f == 0x90000002, "unsafe ADR")
    print("AArch64 direct and GOT pair relaxation, signed edges, pins and fallback passed")
