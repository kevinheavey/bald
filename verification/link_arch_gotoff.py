"""AArch64 static GOT base, slot offsets and symbol displacements."""

from pathlib import Path
import shutil
import struct

from link_arch_audit import audit_damage, stripped
from link_arch_got import got_section
from link_arch_tools import assemble, damage, execute, reference, reject, word
from link_reference_tools import at, require, run, symbols


def base_checks(args, inputs, name):
    data = Path(name).read_bytes()
    run(args.ref, "--audit", name, *inputs)
    Path("goff-stripped").write_bytes(stripped(data))
    run(args.ref, "--audit-stripped", "goff-stripped", *inputs)
    labels = symbols(name)
    pc, base = labels["_start"][0], labels["_GLOBAL_OFFSET_TABLE_"][0]
    first = base + (word(data, pc+12) >> 5 & 65535)
    second = base + (word(data, pc+20) >> 10 & 4095)*8
    require(abs(first-second) == 8, "wrong slot spacing")
    for addr, key in [(first, "first"), (second, "second")]:
        require(struct.unpack_from("<Q", data, at(data, addr))[0] == labels[key][0], "wrong slot")
    changes = [pc, pc+4, pc+8, pc+12, pc+20, first, second]
    audit_damage(args.ref, inputs, data, [at(data, n) for n in changes])
    if qemu := shutil.which("qemu-aarch64"):
        execute(qemu, name, 42)
    return changes


def got_offsets(args):
    def obj(name, code):
        return assemble(args.clang, "aarch64", "goff-" + name, code)

    entry = """
.globl _start,first,second
_start:
    adrp x3,_GLOBAL_OFFSET_TABLE_
    add x3,x3,:lo12:_GLOBAL_OFFSET_TABLE_
    .reloc ., R_AARCH64_MOVW_GOTOFF_G1, first
    movz x0,#0,lsl #16
    .reloc ., R_AARCH64_MOVW_GOTOFF_G0_NC, first
    movk x0,#0
    ldr x4,[x3,x0]
    .reloc ., R_AARCH64_LD64_GOTOFF_LO15, second
    ldr x2,[x3]
    ldr w0,[x4]
    ldr w1,[x2]
    add w0,w0,w1
    mov w8,#93
    svc #0
"""
    start = obj("entry", entry)
    provider = obj("provider", ".data\n.globl first,second\nfirst: .word 29\nsecond: .word 13")
    inputs = ["--gc-sections", start, provider]
    data, labels = reference(args.ref, "goff", 183, inputs)
    base = labels["_GLOBAL_OFFSET_TABLE_"]
    require(got_section(data) == (base, 24) and word(data, base) == 0, "incorrect table origin")
    damage(args.ref, inputs, data, *base_checks(args, inputs, "goff"), base)
    if args.bald:
        run(args.bald, "--flavor", "ld.bfd", "-static", "-o", "goff-bald", *inputs)
        base_checks(args, inputs, "goff-bald")
    if linker := shutil.which("aarch64-linux-gnu-ld"):
        run(linker, "-z", "separate-code", "-static", "-o", "goff-gnu", *inputs)
        base_checks(args, inputs, "goff-gnu")

    # A reference to the anchor should not extract a library member
    # that happens to define it. Keep the real provider in the library.
    wrong = obj("wrong", """
.data
.globl _GLOBAL_OFFSET_TABLE_,unexpected
_GLOBAL_OFFSET_TABLE_:
unexpected: .quad 123
""")
    run("ar", "rcs", "goff.a", wrong, provider)
    inputs = [start, "goff.a"]
    data, labels = reference(args.ref, "goff-archive", 183, inputs)
    require("unexpected" not in labels and got_section(data)[0] == labels["_GLOBAL_OFFSET_TABLE_"],
            "extracted a spurious GOT definition")
    base_checks(args, inputs, "goff-archive")
    # An indirect pair becomes direct, but the live GOT base and its
    # reserved zero word must remain even after the last slot disappears.
    keep = obj("keep", """
.globl _start
_start:
    adrp x1,_GLOBAL_OFFSET_TABLE_
    add x1,x1,:lo12:_GLOBAL_OFFSET_TABLE_
    adrp x2,:got:first
    ldr x2,[x2,:got_lo12:first]
    ldr x0,[x1]
    ldr w2,[x2]
    add x0,x0,x2
    add x0,x0,#13
    mov w8,#93
    svc #0
""")
    inputs = ["--gc-sections", keep, provider]
    data, labels = reference(args.ref, "goff-keep", 183, inputs)
    base = labels["_GLOBAL_OFFSET_TABLE_"]
    require(got_section(data) == (base, 8) and word(data, base) == 0, "lost live GOT anchor")
    Path("bare-keep").write_bytes(stripped(data))
    run(args.ref, "--audit-stripped", "bare-keep", *inputs)
    audit_damage(args.ref, inputs, data, [at(data, base)])
    if qemu := shutil.which("qemu-aarch64"):
        execute(qemu, "goff-keep", 42)

    # The offsets use the exact GOT base. Arrange a negative symbol
    # displacement and make the slots straddle the page boundary.
    Path("goff.ld").write_text("""
SECTIONS {
  . = 0x420000;
  .data : { *(.data) }
  . = 0x430ff0;
  .got : { *(.got) }
  . = 0x440000;
  .text : { *(.text) }
}
""")
    more = obj("fields", entry + """
.globl fields
fields:
    .reloc ., R_AARCH64_GOTREL64, first+1
    .quad 0
    .reloc ., R_AARCH64_GOTREL32, second-3
    .word 0
    .reloc ., R_AARCH64_MOVW_GOTOFF_G0, first
    movn x8,#0
    .reloc ., R_AARCH64_MOVW_GOTOFF_G3, second
    movz x9,#0,lsl #48
    .reloc ., R_AARCH64_MOVW_GOTOFF_G2_NC, second
    movk x9,#0,lsl #32
    .reloc ., R_AARCH64_MOVW_GOTOFF_G1_NC, second
    movk x9,#0,lsl #16
    .reloc ., R_AARCH64_MOVW_GOTOFF_G0_NC, second
    movk x9,#0
    .reloc ., R_AARCH64_MOVW_GOTOFF_G2, first
    movn x10,#0,lsl #32
""")
    inputs = ["-T", "goff.ld", "--no-relax", more, provider]
    data, labels = reference(args.ref, "goff-long", 183, inputs)
    p, base = labels["fields"], labels["_GLOBAL_OFFSET_TABLE_"]
    require(base == 0x430ff0 and
            struct.unpack_from("<qi", data, at(data, p)) == (0x420001-base, 0x420001-base),
            "wrong signed displacements")
    require(struct.unpack_from("<6I", data, at(data, p+12)) ==
            (0xd2800108, 0xd2e00009, 0xf2c00009, 0xf2a00009, 0xf2800209, 0xd2c0000a),
            "MOVW_GOTOFF instructions")
    base_checks(args, inputs, "goff-long")
    audit_damage(args.ref, inputs, data, [at(data, p+i) for i in [0, 8, 12, 16, 20, 24, 28, 32]])

    # A table-relative datum doesn't need a slot. An absolute target
    # and the observed signed displacement still expose the table base.
    tiny = obj("base", """
.globl _start,only
_start:
    .reloc ., R_AARCH64_GOTREL32, only
    .word 0
""")
    inputs = [tiny, "--defsym=only=0x408000"]
    data, labels = reference(args.ref, "goff-base", 183, inputs)
    base, length = got_section(data)
    require(length == 8 and word(data, labels["_start"]) == (0x408000-base) % (1 << 32),
            "unexpected slot for GOTREL32")
    Path("goff-base-bare").write_bytes(stripped(data))
    run(args.ref, "--audit-stripped", "goff-base-bare", *inputs)
    reject(args.ref, "GOTREL32 out of range", tiny, f"--defsym=only={base+(1<<31)}")
    reject(args.ref, "unexpected GOT addend", obj("badadd", entry.replace("LO15, second",
           "LO15, second+8")), provider)
    reject(args.ref, "expected MOVK", obj("badmov", entry.replace("movk", "movz")), provider)
    reject(args.ref, "expected 64-bit GOT", obj("badload", entry.replace("ldr x2", "ldr w2")), provider)
    print("AArch64 static GOT anchor, MOVW, slot loads and signed data offsets passed")
