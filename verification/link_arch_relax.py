"""RISC-V relaxation, mandatory padding and multiple layout passes."""

from pathlib import Path
import shutil
import struct

from link_arch_riscv import cj_delta, half, rv_object
from link_arch_tools import compare, damage, distant, reference, reject, signed, word
from link_reference_tools import at, require, run, symbol_table_header


def relocation(raw, code):
    _, rows = symbol_table_header(raw)
    for p in rows:
        if struct.unpack_from("<I", raw, p + 4)[0] == 4:
            start, length = struct.unpack_from("<QQ", raw, p+24)
            for pos in range(start, start + length, 24):
                if struct.unpack_from("<I", raw, pos + 8)[0] == code:
                    return pos
    raise AssertionError(f"missing relocation {code}")


def padding(image, begin, end):
    while begin < end:
        if half(image, begin) == 1:
            begin += 2
        else:
            require(word(image, begin) == 0x13, "non-NOP alignment fill")
            begin += 4
    require(begin == end, "truncated padding instruction")


def alignment(args):
    qemu = shutil.which("qemu-riscv64")
    start = rv_object(args, "align", """
.globl _start, first, second, after, info
.type _start,@function
_start:
    call x
    .p2align 4
first:
    call x
    c.nop
    .p2align 3
second:
    tail y
after: ret
.size _start, .-_start
.data
info:
    .quad first, second, after
    .word after - _start
""")
    provider = rv_object(args, "align-provider", """
.globl x, y
x:  li a0,41
    ret
y:  addi a0,a0,1
    li a7,93
    ecall
""")
    for mode, flags, second, size in [
        ("auto", [], 24, 2), ("off", ["--no-relax"], 32, 8),
        ("on", ["--no-relax", "--relax"], 24, 2),
    ]:
        path = "aligned-" + mode
        inputs = [*flags, start, provider]
        image, syms = reference(args.ref, path, 243, inputs)
        pc = syms["_start"]
        step = 8 if mode == "off" else 4
        require(syms["first"] == pc + 16 and pc % 16 == 0 and
                syms["second"] == pc + second and syms["after"] == pc + second + size,
                ("stale label after ALIGN", syms))
        padding(image, pc+step, pc+16)
        padding(image, pc+16+step+2, pc+second)
        require(struct.unpack_from("<3QI", image, at(image, syms["info"])) ==
                (pc+16, pc+second, pc+second+size, second+size), "stale data after ALIGN")
        lengths = [int(line.split()[2]) for line in run("readelf", "-Ws", path).splitlines()
                   if line.endswith(" _start")]
        require(lengths == [second+size+2], "stale function extent")
        if size == 2:
            insn = half(image, pc+second)
            require(insn & 0xe003 == 0xa001 and pc+second+cj_delta(insn) == syms["y"], "C.J")
        damage(args.ref, inputs, image, pc+step, pc+second, syms["info"]+16)
        compare(args, qemu, path, inputs, 42)

    # LLVM may use an extra C.NOP in the reservation even with no
    # compressed ISA. All surviving instructions must still be 32-bit.
    plain = rv_object(args, "align-i", """
.globl _start, aligned, next
_start:
    call next
    .p2align 4
aligned:
    li a7,93
    ecall
next:
    li a0,42
    ret
""", "-march=rv64i", "-mabi=lp64")
    for n, flags in [(4, []), (8, ["--no-relax"])]:
        path = f"aligned-i-{n}"
        inputs = [*flags, plain]
        image, syms = reference(args.ref, path, 243, inputs)
        pc = syms["_start"]
        require(syms["aligned"] == pc+16 and
                all(word(image, pc+i) == 0x13 for i in range(n, 16, 4)), "RV64I NOP fill")
        compare(args, qemu, path, inputs, 42)

    raw = bytearray(Path(start).read_bytes())
    align = relocation(raw, 43)
    for pos, new, reason in [(align+16, 11, "ALIGN reservation"),
                             (align+12, 1, "invalid ALIGN section or symbol")]:
        bad = raw.copy()
        bad[pos] = new
        Path("bad-align.o").write_bytes(bad)
        reject(args.ref, reason, "bad-align.o", provider)

    bad = rv_object(args, "bad-nop", """.globl _start
.p2align 2
_start: .2byte 0
.reloc _start, R_RISCV_ALIGN, 2
ret
""")
    reject(args.ref, "expected ALIGN NOP", bad)
    print("RISC-V ALIGN, compressed tail calls and --no-relax checks passed")


def widths(args):
    qemu = shutil.which("qemu-riscv64")
    tail = rv_object(args, "widen", """.globl _start, end
_start: tail dest
end: ret
""")
    target = rv_object(args, "destination", """.section .text.dest,"ax",@progbits
.globl dest
dest: li a0,42
    li a7,93
    ecall
""")
    for gap, size in [(0, 2), (13, 4), (21, 8)]:
        inputs = [tail, distant(target, 1 << gap) if gap else target]
        name = "width-" + str(size)
        image, syms = reference(args.ref, name, 243, inputs)
        pc = syms["_start"]
        require(syms["end"] == pc + size, "wrong call widening")
        if size == 2:
            require(pc + cj_delta(half(image, pc)) == syms["dest"], "narrow tail")
        elif size == 4:
            require(word(image, pc) & 0xfff == 0x6f, "JAL x0")
        else:
            require(word(image, pc) & 0x7f == 0x17 and word(image, pc+4) & 0xfff == 0x67, "long tail")
        compare(args, qemu, name, inputs, 42)

    source = rv_object(args, "lui", """.globl _start, low
_start: lui a0,%hi(amount)
low: addi a0,a0,%lo(amount)
    li a7,93
    ecall
""")
    for value, size in [(0x102a, 2), (0x1f02a, 2), (0x2002a, 4), (0x2a, 0)]:
        inputs = [source, f"--defsym=amount={value}"]
        name = f"lui-{value}"
        image, syms = reference(args.ref, name, 243, inputs)
        pc = syms["_start"]
        require(syms["low"] == pc+size, ("C.LUI selection", value))
        if size == 2:
            w = half(image, pc)
            high = signed((w >> 12 & 1) << 5 | (w >> 2 & 31), 6)
            require(w & 0xef83 == 0x6501 and high == (value+2048)//4096, "wrong C.LUI")
        compare(args, qemu, name, inputs, 42)
    print("RISC-V C.J, JAL, long tail and C.LUI selection passed")


def cascade(args):
    # The second C.J is initially at the lower boundary. Restoring
    # the first pair makes that displacement six bytes too negative.
    start = rv_object(args, "cascade-c", """.globl _start, mid, end
_start: tail far
mid: tail lower
end: ret
""")
    image, sym = reference(args.ref, "cascade-c", 243, [
        start, "--defsym=far=0x600000", "--defsym=lower=0x400802"])
    pc = sym["_start"]
    require(sym["mid"] == pc + 8 and sym["end"] == pc + 12 and
            word(image, pc + 8) & 4095 == 0x6f, "missed C.J overflow after widening")

    # Alignment at the end of a restored pair needs zero bytes.
    gap = rv_object(args, "align-empty", """.globl _start, mid, end
_start: tail far
mid:
    .p2align 3
end: ret
""")
    for name, dest, width in [("forward", 0x401080, 2), ("back", 0x280000, 8)]:
        image, sym = reference(args.ref, "align-empty-" + name, 243, [gap, f"--defsym=far={dest}"])
        pc = sym["_start"]
        require(sym["mid"] == pc + width and sym["end"] == pc + 8, "padding reflow")
        padding(image, sym["mid"], sym["end"])

    # A 32-bit JAL with a hint may become a jump, never C.JAL on RV64.
    # LLVM 18 emits bare JAL rows. Newer assemblers can append RELAX.
    # Request both inputs explicitly so the same decisions are tested.
    for hint in [False, True]:
        marker = ".reloc ., R_RISCV_RELAX, 0" if hint else ""
        jumps = rv_object(args, "jumps", f""".globl _start, rd0, stop, dest
_start:
    .reloc ., R_RISCV_JAL, dest
    {marker}
    .word 0xef
rd0:
    .reloc ., R_RISCV_JAL, dest
    {marker}
    .word 0x6f
stop: ret
""")
        image, sym = reference(args.ref, f"jumps-{hint}", 243, [jumps, "--defsym=dest=0x401020"])
        pc = sym["_start"]
        require(sym["rd0"] == pc+4 and word(image, pc) & 0xfff == 0xef, "lost JAL ra")
        if hint:
            require(sym["stop"] == pc+6 and cj_delta(half(image, pc+4)) == 28, "JAL relaxation")
        else:
            require(sym["stop"] == pc+8 and word(image, pc+4) == 0x01c0006f, "unhinted JAL")

    # A symbol or a literal address inside a replaced instruction pins it.
    for i, extra in enumerate([".globl inside\n.set inside, _start+4",
                               ".data\n.quad _start+4"]):
        obj = rv_object(args, "pin-c", ".globl _start, end\n_start: tail x\nend: ret\n" + extra)
        _, sym = reference(args.ref, f"pin-c-{i}", 243, [obj, "--defsym=x=0x401080"])
        require(sym["end"] == sym["_start"]+8, "lost address inside relaxed instruction")
    print("RISC-V repeated widening, zero padding and pinned pairs passed")
