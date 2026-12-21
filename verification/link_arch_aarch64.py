"""AArch64 immediate, data and control-flow fields beyond BL and ADRP."""

from pathlib import Path
import shutil
import struct

from link_arch_tools import assemble, compare, damage, reference, reject, signed, word
from link_reference_tools import at, require, run, symbols


def immediates(args):
    ref = args.ref
    qemu = shutil.which("qemu-aarch64")

    def obj(name, source):
        return assemble(args.clang, "aarch64", name, source)

    start = obj("small", """
.globl _start
_start:
    adr x3, value
    ldr w0, value
    ldr w4, [x3]
    cmp w0, w4
    b.ne fail
    cbz w0, fail
    tbz w0, #1, fail
    tbnz w0, #1, success
""")
    finish = obj("finish", """
.globl fail, success, value
fail: mov w0, #1
success:
    mov x8, #93
    svc #0
.section .rodata,"a",%progbits
value: .word 42
""")
    for name, inputs in [("small-pos", [start, finish]), ("small-neg", [finish, start])]:
        image, sym = reference(ref, name, 183, inputs)
        pc, target = sym["_start"], sym["value"]
        insn = word(image, pc)
        adr = signed((insn >> 5 & 0x7ffff) << 2 | (insn >> 29 & 3), 21)
        require(pc + adr == target and insn & 0x9f00001f == 0x10000003, "ADR")
        for off, width, label in [(4, 19, "value"), (16, 19, "fail"), (20, 19, "fail"),
                                  (24, 14, "fail"), (28, 14, "success")]:
            delta = signed(word(image, pc + off) >> 5 & ((1 << width) - 1), width) * 4
            require(pc + off + delta == sym[label], label)
        damage(ref, inputs, image, pc, pc + 4, pc + 16, pc + 24)
        compare(args, qemu, name, inputs, 42)

    moves = obj("moves", """
.globl _start, rel
_start:
    movz x3, #:abs_g3:value
    movk x3, #:abs_g2_nc:value
    movk x3, #:abs_g1_nc:value
    movk x3, #:abs_g0_nc:value
    ldr w0, [x3]
    b success
rel:
    movz x5, #:prel_g1:value
    movk x5, #:prel_g0_nc:value+4
    movz x6, #:abs_g0_s:base-43
""")
    inputs = [moves, finish, "--defsym=base=0"]
    image, sym = reference(ref, "mov-wide", 183, inputs)
    pc, rel = sym["_start"], sym["rel"]
    addr = sum((word(image, pc + 4*i) >> 5 & 65535) << (48-i*16) for i in range(4))
    require(addr == sym["value"], "MOVZ/MOVK address")
    high = word(image, rel)
    require(high >> 29 == (4 if addr < rel else 6), "MOVN/MOVZ selection")
    if addr < rel:
        high = ~high
    require(((high >> 5 & 65535) << 16 | (word(image, rel+4) >> 5 & 65535)) ==
            (addr - rel) & 0xffffffff, "MOVW_PREL")
    require(word(image, rel+8) == 0x92800546, "MOVN sign")
    damage(ref, inputs, image, rel, rel + 4, rel + 8)
    compare(args, qemu, "mov-wide", inputs, 42)

    simd = obj("simd", """
.globl _start
_start:
    adrp x4, table
    ldr q0, [x4, :lo12:table+16]
    ldr d1, [x4, :lo12:table+8]
    ldr s2, [x4, :lo12:table+4]
    umov w0, v0.s[0]
    b success
""")
    table = obj("table", """
.data
.balign 16
.globl table
table: .quad 0,0,42,0
""")
    inputs = [simd, finish, table]
    image, sym = reference(ref, "vector", 183, inputs)
    pc = sym["_start"]
    for offset, scale in [(4, 16), (8, 8), (12, 4)]:
        require((word(image, pc + offset) >> 10 & 4095) * scale == (sym["table"] + scale) % 4096,
                "SIMD load scale")
    compare(args, qemu, "vector", inputs, 42)

    fields = obj("a64-data", """
.globl _start, fields
_start: b success
.data
fields:
    .quad value - .
    .word value - .
    .hword near - .
    .hword base
    .word base-65536
""")
    near = obj("near", ".data\n.globl near\nnear: .long 0")
    inputs = [fields, finish, near, "--defsym=base=65535"]
    image, sym = reference(ref, "data-fields", 183, inputs)
    p = sym["fields"]
    require(struct.unpack_from("<qihHI", image, at(image, p)) ==
            (sym["value"] - p, sym["value"] - p - 8, sym["near"] - p - 12, 65535, 0xffffffff),
            "relative and absolute data")
    damage(ref, inputs, image, p, p+8, p+13, p+15, p+19)
    for linker, path in [(args.bald, "fields.bald"), (args.lld, "fields.lld")]:
        if linker:
            run(linker, "-static", "-o", path, *inputs)
            other = Path(path).read_bytes()
            syms = symbols(path)
            base = syms["fields"][0]
            delta = syms["value"][0] - base
            require(struct.unpack_from("<qihHI", other, at(other, base)) ==
                    (delta, delta - 8, syms["near"][0] - base - 12, 65535, 0xffffffff), path)
    reject(ref, "ABS16 out of range", fields, finish, near, "--defsym=base=65536")
    reject(ref, "MOV wide out of range", moves, finish, "--defsym=base=0x20000")
    for op, extent in [("tbnz w2, #5,", 32768), ("cbnz x3,", 1048576),
                       ("ldr w0,", 1048576), ("adr x5,", 1048576)]:
        edge = obj("edge", ".globl _start\n_start: " + op + " dest")
        last = 0x401000 + extent - (1 if op.startswith("adr") else 4)
        reference(ref, "edge-" + op[:3], 183, [edge, f"--defsym=dest={last}"])
        reference(ref, "edge-neg-" + op[:3], 183,
                  [edge, f"--defsym=dest={0x401000 - extent}"])
        reason = "ADR out of range" if op.startswith("adr") else "distant AArch64"
        reject(ref, reason, edge, f"--defsym=dest={0x401000 + extent}")
        reject(ref, reason, edge, f"--defsym=dest={0x401000 - extent - 4}")
    for kind, expected in [("CONDBR19", "conditional branch"), ("LD_PREL_LO19", "literal load"),
                           ("TSTBR14", "TBZ/TBNZ"), ("MOVW_UABS_G0", "MOV wide"),
                           ("LDST128_ABS_LO12_NC", "unsigned-offset load/store")]:
        wrong = obj("wrong-op", ".globl _start\n_start: nop\n.reloc _start, R_AARCH64_" +
                    kind + ", _start")
        reject(ref, expected, wrong)
    weak = obj("weak-call", """.globl _start
.weak absent
_start:
    mov w0, #42
    bl absent
    mov x8, #93
    svc #0
""")
    image, sym = reference(ref, "fallthrough", 183, [weak])
    require(word(image, sym["_start"] + 4) == 0x94000001, "weak CALL26 fallthrough")
    compare(args, qemu, "fallthrough", [weak], 42)
    print("AArch64 small branches, literal loads, MOV wide, SIMD and data checks passed")
