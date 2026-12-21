"""Check RV64 control-flow and address relocations in their final layout."""

from pathlib import Path
import shutil
import struct

from link_arch_audit import audit_damage
from link_arch_tools import assemble, compare, damage, execute, reference, reject, signed, word
from link_reference_tools import at, require, run, symbols


def rv_object(args, name, source, *flags):
    return assemble(args.clang, "riscv64", "rv-" + name, source, *flags)


def half(image, address):
    return struct.unpack_from("<H", image, at(image, address))[0]


def cb_delta(w):
    return signed((w >> 12 & 1) << 8 | (w >> 5 & 3) << 6 | (w >> 2 & 1) << 5 |
                  (w >> 10 & 3) << 3 | (w >> 3 & 3) << 1, 9)


def cj_delta(w):
    return signed((w >> 12 & 1) << 11 | (w >> 8 & 1) << 10 | (w >> 9 & 3) << 8 |
                  (w >> 6 & 1) << 7 | (w >> 7 & 1) << 6 | (w >> 2 & 1) << 5 |
                  (w >> 11 & 1) << 4 | (w >> 3 & 7) << 1, 12)


def b_delta(w):
    return signed((w >> 31) << 12 | (w >> 7 & 1) << 11 |
                  (w >> 25 & 63) << 5 | (w >> 8 & 15) << 1, 13)


def jal_delta(w):
    return signed((w >> 31) << 20 | (w >> 12 & 255) << 12 |
                  (w >> 20 & 1) << 11 | (w >> 21 & 1023) << 1, 21)


def i_low(w):
    return signed(w >> 20, 12)


def s_low(w):
    return signed((w >> 25) << 5 | (w >> 7 & 31), 12)


def control(args):
    ref = args.ref
    qemu = shutil.which("qemu-riscv64")
    body = """
.globl _start, retpc
    c.nop
_start:
    c.li a0,0
    c.bnez a0, .Lbad
    call answer
retpc:
    c.j .Ldone
.Lbad:
    c.li a0,1
    c.beqz a0, .Lbad
.Ldone:
    li a7,93
    ecall
"""
    start = rv_object(args, "compressed", body)
    answer = rv_object(args, "answer", ".globl answer\nanswer: li a0,42\nret")
    simple = rv_object(args, "no-c", ".globl answer\nanswer: li a0,42\nret",
                       "-march=rv64imafd", "-mabi=lp64d")
    for name, inputs in [
        ("rv-c", [start, answer]), ("rv-c-mixed", [simple, start]),
        ("rv-c-reverse", [start, simple]),
    ]:
        image, sym = reference(ref, name, 243, inputs)
        require(struct.unpack_from("<I", image, 48)[0] == 5, "wrong RVC/float flags")
        pc, ret = sym["_start"], sym["retpc"]
        require(pc % 4 == 2 and ret == pc + 8, "halfword PC after relaxation")
        require(cb_delta(half(image, pc+2)) == ret - pc and
                cj_delta(half(image, ret)) == 6 and cb_delta(half(image, ret+4)) == -2,
                "compressed branch target")
        damage(ref, inputs, image, pc+2, ret, ret+5)
        compare(args, qemu, name, inputs, 42)

    # Explicit relocations keep LLVM from widening these branch operands.
    for kind, opcode, mask, size, extent, decode in [
        ("RVC_JUMP", 0xa001, 0xe003, 2, 2048, cj_delta),
        ("RVC_BRANCH", 0xc101, 0xe383, 2, 256, cb_delta),
        ("BRANCH", 0x00b51263, 0x01fff07f, 4, 4096, b_delta),
        ("JAL", 0xfef, 0xfff, 4, 1048576, jal_delta),
    ]:
        case = rv_object(args, "bounds", f"""
.globl _start, dest
_start: .{size}byte {opcode}
.reloc _start, R_RISCV_{kind}, dest
""")
        for delta in [-extent, -2, 2, extent-2]:
            name = f"{kind}-{delta}"
            inputs = [case, f"--defsym=dest={0x401000+delta}"]
            image, sym = reference(ref, name, 243, inputs)
            pc = sym["_start"]
            inst = (half if size == 2 else word)(image, pc)
            require(decode(inst) == delta and inst & mask == opcode & mask,
                    (kind, delta, hex(inst)))
            if delta == -extent:
                audit_damage(ref, inputs, image, [at(image, pc)+i for i in range(size)])
        for delta in [-extent-2, extent]:
            reject(ref, "distant", case, f"--defsym=dest={0x401000+delta}")
        reject(ref, "invalid RV64", case, "--defsym=dest=0x401001")

    soft = rv_object(args, "soft", ".globl other\nother: ret", "-march=rv64i", "-mabi=lp64")
    reject(ref, "incompatible RISC-V ABI", start, answer, soft)
    run("ar", "rcs", "abi.a", soft, answer)
    image, _ = reference(ref, "lazy-abi", 243, [start, "abi.a"])
    require(struct.unpack_from("<I", image, 48)[0] == 5, "unused member influenced ABI")
    for flag in (8, 16, 32):
        bad = bytearray(Path(answer).read_bytes())
        bad[48] |= flag
        Path("flags.o").write_bytes(bad)
        reject(ref, "incompatible RISC-V ABI", start, "flags.o")
    print("RISC-V ABI, compressed code and branch boundaries passed")


def addresses(args):
    ref = args.ref
    qemu = shutil.which("qemu-riscv64")
    data = rv_object(args, "address-data", """
.section .sdata,"aw",@progbits
.globl item
item: .word 41,0
.section .sbss,"aw",@nobits
.globl zero
zero: .space 8
""")
    for mode, fields in [
        ("pc", """auipc a3,%pcrel_hi(item)
    lw a0,%pcrel_lo(anchor)(a3)
    sw a0,%pcrel_lo(anchor)(a3)"""),
        ("abs", """lui a3,%hi(item)
    lw a0,%lo(item)(a3)
    sw a0,%lo(item)(a3)"""),
    ]:
        start = rv_object(args, "address-" + mode, f"""
.globl _start, anchor, readback
_start:
    call relay
anchor:
    {fields}
    addi a0,a0,1
    li a7,93
    ecall
relay: ret
.data
readback:
    .word item
    .word anchor-.
    .quad anchor
""")
        inputs = [start, data]
        for name, addr, args_in in [
            ("natural", None, inputs),
            ("carry", 0x410804, ["-T", "carry.ld", *inputs]),
        ]:
            if addr:
                Path("carry.ld").write_text("""
SECTIONS {
  . = 0x410804;
  .small : { *(.sdata*) }
  .data : { *(.data*) }
  .sbss : { *(.sbss*) }
  . = 0x420000;
  .code : { *(.text*) }
}
""")
            path = "address-" + mode + "-" + name
            image, sym = reference(ref, path, 243, args_in)
            pc = sym["anchor"]
            require(pc == sym["_start"]+4, "stale upper relocation anchor")
            if addr:
                require(sym["item"] == addr, "small data placement")
            base = (pc if mode == "pc" else 0) + signed(word(image, pc) & 0xfffff000, 32)
            require(base + i_low(word(image, pc+4)) == sym["item"] and
                    base + s_low(word(image, pc+8)) == sym["item"], "split address")
            where = sym["readback"]
            require(struct.unpack_from("<IiQ", image, at(image, where)) ==
                    (sym["item"], pc-where-4, pc), "address data")
            damage(ref, args_in, image, pc, pc+6, pc+9, where)
            if not addr:
                compare(args, qemu, path, args_in, 42)
            elif qemu:
                execute(qemu, path, 42)
    missing = rv_object(args, "no-upper", """.globl _start
_start: .word 0x00052503
.reloc _start, R_RISCV_PCREL_LO12_I, _start
""")
    reject(ref, "no matching upper", missing)
    print("RISC-V absolute and PC-relative address pairs and data checks passed")


def differences(args):
    ref = args.ref
    qemu = shutil.which("qemu-riscv64")
    target = rv_object(args, "difference-target", ".globl next\nnext: li a0,42\nret")
    entry = rv_object(args, "difference", """
.globl _start, resume, info
_start: call next
resume:
    li a7,93
    ecall
.data
info:
    .byte resume-_start
    .2byte resume-_start
    .4byte resume-_start
    .8byte resume-_start
    .uleb128 resume-_start
    .byte 0xc0
.reloc info+16, R_RISCV_SET6, resume
.reloc info+16, R_RISCV_SUB6, _start
    .4byte 0
.reloc info+17, R_RISCV_32_PCREL, resume
    .byte 0x80,0
.reloc info+21, R_RISCV_SET_ULEB128, resume
.reloc info+21, R_RISCV_SUB_ULEB128, _start
""")
    inputs = [entry, target]
    path = "rv-differences"
    image, sym = reference(ref, path, 243, inputs)
    p = sym["info"]
    values = struct.unpack_from("<BHIQBBiBB", image, at(image, p))
    require(values == (4, 4, 4, 4, 4, 0xc4, sym["resume"]-p-17, 0x84, 0), values)
    damage(ref, inputs, image, p, p+2, p+12, p+15, p+16, p+21, p+22)
    compare(args, qemu, path, inputs, 42)
    if qemu:
        for tool, suffix in [(args.bald, ".bald"), (args.lld, ".lld")]:
            if tool:
                other = Path(path + suffix).read_bytes()
                table = symbols(path + suffix)
                where = table["info"][0]
                diff = table["resume"][0] - table["_start"][0]
                fields = struct.unpack_from("<BHIQBBiBB", other, at(other, where))
                require(fields == (diff, diff, diff, diff, diff, 0xc0+diff,
                                   table["resume"][0]-where-17, 0x80+diff, 0), (suffix, fields))
    for source, reason in [
        (".byte 0x80", "unterminated"),
        (".byte 0", "expected SET_ULEB128/SUB_ULEB128"),
        (".byte 0\n.reloc t, R_RISCV_SUB_ULEB128, _start", "overlapping"),
    ]:
        # A SUB without the immediately preceding SET cannot continue it.
        bad = rv_object(args, "truncated", f""".globl _start
_start: ret
.data
t: {source}
.reloc t, R_RISCV_SET_ULEB128, _start
""")
        reject(ref, reason, bad)
    over = rv_object(args, "uleb-bounds", """.globl _start, lhs, rhs
_start: ret
.data
t: .byte 0
.reloc t, R_RISCV_SET_ULEB128, lhs
.reloc t, R_RISCV_SUB_ULEB128, rhs
""")
    for difference in [-1, 128]:
        reject(ref, "ULEB128 out of range", over, f"--defsym=lhs={1+difference}", "--defsym=rhs=1")
    print("RISC-V composed symbol differences and ULEB128 checks passed")


def compiler(args):
    qemu = shutil.which("qemu-riscv64")
    entry = rv_object(args, "c-entry", """.globl _start
_start:
    call calculate
    li a7,93
    ecall
""")
    for mode, flags in [("medlow", ["-fno-pic"]), ("medany", ["-fno-pic", "-mcmodel=medany"])]:
        inputs = ["--gc-sections", entry]
        for unit, source in [("calc", """
            extern int plus(int a);
            extern int value;
            static volatile int state = 3;
            int calculate(void) {
                if (value != 32) return 2;
                state += value;
                return plus(state) + 1;
            }"""), ("provider", "int value = 32; int plus(int x) { return x + 6; }")]:
            name = f"rv-{mode}-{unit}.o"
            run(args.clang, "--target=riscv64-linux-gnu", "-O2", "-ffreestanding",
                "-fno-asynchronous-unwind-tables", "-fno-unwind-tables", *flags,
                "-c", "-x", "c", "-o", name, "-", source=source)
            inputs.append(name)
        path = "rv-c-" + mode
        reference(args.ref, path, 243, inputs)
        compare(args, qemu, path, inputs, 42)
    print("RISC-V compiler-generated medlow and medany programs passed")
