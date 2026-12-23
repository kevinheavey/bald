"""LoongArch64 signed branches, paired calls, GOT addressing and compiler code."""

from pathlib import Path
import struct

from link_arch_audit import audit_damage
from link_arch_branch_stubs import loong_stubs
from link_arch_cross import program, rust_worker, section, worker
from link_arch_tools import assemble, distant, reject, signed, word
from link_reference_tools import at, named_sections, require, run


def loongarch64(args):
    target = "loongarch64"
    if target not in run(args.clang, "--print-targets"):
        print("Skipping LoongArch64 without a capable Clang")
        return

    def obj(name, source):
        return assemble(args.clang, target, "la-" + name, source)

    def check(name, inputs, **kwargs):
        image, syms = program(args, target, 258, "la-" + name, inputs, **kwargs)
        require(struct.unpack_from("<I", image, 48)[0] == 0x43, "LoongArch ABI")
        return image, syms

    start = obj("start", """
.globl _start, add
_start:
  bl worker
  addi.d $a7, $zero, 93
  syscall 0
.type add, %function
add:
  addi.d $a0, $a0, 2
  jr $ra
""")
    data = obj("data", """
.data
.globl answer, total
answer: .word 10
total: .word 32
""")
    load = obj("load", """
.globl _start, again
_start:
  la.local $a0, answer
  ld.w $a0, $a0, 0
  la.global $a1, total
  ld.w $a1, $a1, 0
  add.w $a0, $a0, $a1
  addi.d $a7, $zero, 93
  syscall 0
.p2align 4
again:
  jr $ra
""")
    hinted = 100 in kinds(load)
    call = obj("call", """
.globl _start
_start:
  pcaddu18i $ra, %call36(entry)
  jirl $ra, $ra, 0
  addi.d $a7, $zero, 93
  syscall 0
""")
    entry = obj("entry", """
.globl entry
entry:
  addi.d $a0, $zero, 42
  jr $ra
""")
    weak = obj("weak", """
.globl _start
.weak opt
_start:
  la.global $a1, opt
  beqz $a1, skip
  bl opt
  pcaddu18i $ra, %call36(opt)
  jirl $ra, $ra, 0
skip:
  addi.d $a0, $zero, 42
  addi.d $a7, $zero, 93
  syscall 0
""")
    rust_worker(target, start, check)
    for frame in [False, True]:
        code = worker(args.clang, target, frame)
        for flag in ["--no-relax", "--relax"]:
            check(("frame" if frame else "worker") + flag, [flag, start, code], frame=frame)
    for flag in ["--no-relax", "--relax"]:
        check("weak" + flag, [flag, weak])
        opts = [flag, load, data]
        image, s = check("addr" + flag, opts)
        pc = s["_start"]
        require(s["again"] % 16 == 0, "LoongArch alignment")
        if flag == "--relax" and hinted:
            for addr, label in [(pc, "answer"), (pc+8, "total")]:
                w = word(image, addr)
                require(w >> 25 == 12 and addr + signed(w >> 5 & 0xfffff, 20)*4 == s[label],
                        "bad PCADDI")
            run(args.ref, "--audit", "la-addr" + flag, "--no-relax", load, data,
                failure="uncaught exception")
        else:
            require(word(image, pc) >> 25 == 13 and word(image, pc+16) >> 22 == 163,
                    "missing PCALAU12I or GOT load")
        audit_damage(args.ref, opts, image, [48, at(image, pc), at(image, pc+8),
                                              at(image, s["total"])])
        opts = [flag, call, entry]
        image, s = check("near" + flag, opts)
        pc = s["_start"]
        short = flag == "--relax" and 100 in kinds(call)
        require(word(image, pc) >> 25 == (42 if short else 15), "wrong call width")
        audit_damage(args.ref, opts, image, [at(image, pc), at(image, pc+4)])
    mixed = obj("mixed", """
.globl _start, nearby, last
_start:
  .rept 16
  la.global $a1, high
  .endr
nearby:
  .rept 16
  la.global $a0, total
  .endr
last:
  ld.w $a0, $a0, 0
  addi.d $a0, $a0, 10
  addi.d $a7, $zero, 93
  syscall 0
""")
    high = obj("high", ".globl high\n.set high, 0x100000000")
    if 100 in kinds(mixed):
        dead = obj("dead", ".data\n.globl unused\nunused: .quad 7")
        for gc in [False, True]:
            opts = ["--relax", mixed, high, data] + (["--gc-sections", dead] if gc else [])
            image, s = check(f"mixed-{gc}", opts, external=False)
            require("unused" not in s, "unused contribution survived section GC")
            pc = s["_start"]
            [got] = named_sections(image, ".got")
            slot, size = struct.unpack_from("<QQ", image, got + 24)
            require(size == 8 and struct.unpack_from("<Q", image, slot)[0] == 1 << 32,
                    "retain only the distant GOT entry")
            require(s["nearby"] == pc+16*8 and s["last"] == s["nearby"]+16*4,
                    "mixed indirect load and PCADDI widths")
            for i in range(16):
                require(word(image, pc+i*8+4) >> 22 == 163 and
                        word(image, s["nearby"]+i*4) >> 25 == 12, "mixed GOT instructions")
            audit_damage(args.ref, opts, image, [slot, at(image, pc+4), at(image, s["nearby"])])
    # The high field must round up for a low operand of -2048.
    Path("la.ld").write_text("""
OUTPUT_ARCH(loongarch)
SECTIONS {
  .text 0x401000 : { *(.text) }
  .got  0x402000 : { *(.got) }
  .data 0x403800 : { *(.data) }
}
""")
    image, s = check("script", ["--no-relax", "-T", "la.ld", load, data], external=False)
    require(s["answer"] == 0x403800 and word(image, s["_start"]+4) >> 10 & 4095 == 2048,
            "expected negative low operand")
    far = distant(entry, 1 << 28)
    image, s = check("far", [call, far], external=False)
    require(s["entry"] - s["_start"] >= 1 << 27 and word(image, s["_start"]) >> 25 == 15,
            "out-of-range CALL36 must stay wide")
    # CALL30 uses PCADDU12I and a nonnegative low ten-bit word displacement.
    raw = bytearray(Path(call).read_bytes())
    struct.pack_into("<I", raw, section(raw), 0x1c000001)
    struct.pack_into("<I", raw, section(raw, ".rela.text")+8, 127)
    Path("la-call30.o").write_bytes(raw)
    check("call30", ["--no-relax", "la-call30.o", far], external=False)
    extreme = distant(entry, 1 << 38)
    reject(args.ref, "distant LoongArch call pair", call, extreme)
    for code, objfile in [(110, call), (127, "la-call30.o")]:
        opts = ["--extend-branches", objfile, extreme]
        image, s = check(f"extreme-{code}", opts, external=False)
        pc = s["_start"]
        require(word(image, pc) >> 25 == (15 if code == 110 else 14) and
                word(image, pc+4) & 1023 == 33, "lost call-pair registers")
        audit_damage(args.ref, opts, image, [at(image, pc+i) for i in (0, 4, 16, 20, 36)])
    raw[section(raw)+4] ^= 32
    Path("la-mismatch.o").write_bytes(raw)
    reject(args.ref, "matched JIRL", "la-mismatch.o", entry)

    branches = obj("branches", """
.globl _start, finish
_start:
  addi.d $a0, $zero, 1
  beq $a0, $zero, entry
  bnez $a0, entry
  break 1
finish:
  addi.d $a7, $zero, 93
  syscall 0
""")
    back = obj("back", """
.globl entry
entry:
  addi.d $a0, $zero, 42
  b finish
""")
    image, s = check("branches", [branches, back])
    audit_damage(args.ref, [branches, back], image,
                 [at(image, pc) for pc in [s["_start"]+4, s["_start"]+8, s["entry"]+4]])
    reject(args.ref, "distant LoongArch branch", branches, far)
    loong_stubs(args, obj, check)
    raw = bytearray(Path(branches).read_bytes())
    raw[section(raw)+7] = 0
    Path("la-invalid.o").write_bytes(raw)
    reject(args.ref, "two-register branch", "la-invalid.o", back)
    raw = bytearray(Path(data).read_bytes())
    raw[48] = 0x41
    Path("la-soft.o").write_bytes(raw)
    reject(args.ref, "LoongArch ABI flags", load, "la-soft.o")
    if 102 in kinds(load):
        raw = bytearray(Path(load).read_bytes())
        raw[section(raw)+36] ^= 1
        Path("la-align.o").write_bytes(raw)
        reject(args.ref, "ALIGN NOPs", "la-align.o", data)
    # GCC names a symbol in ALIGN. The addend then holds log2 of the
    # alignment and a limit. Past the limit all the padding goes. Clang
    # would add the offset of a local label to that addend.
    for power, limit in [(3, 0), (4, 0), (4, 8), (5, 12)]:
        for before in range(2**power//4):
            name = f"named-align-{power}-{limit}-{before}"
            code = obj(name, f"""
.p2align {power}
.globl _start, after, pad
_start:
  .rept {before}
  addi.d $a1, $a1, 1
  .endr
pad:
  .reloc ., R_LARCH_ALIGN, pad+{limit*256+power}
  .rept {2**power//4-1}
  nop
  .endr
after:
  addi.d $a0, $zero, 42
  addi.d $a7, $zero, 93
  syscall 0
""")
            pad = -before*4 % 2**power
            expected = before*4 + (0 if limit and pad > limit else pad)
            for flag in ["--no-relax", "--relax"]:
                _, syms = check(name + flag, [flag, code])
                require(syms["after"] - syms["_start"] == expected, (name, flag, expected))
    raw = bytearray(Path(code).read_bytes())
    [rela] = named_sections(raw, ".rela.text")
    table, = struct.unpack_from("<Q", raw, rela+24)
    raw[table+16] = 64
    Path("la-named-align.o").write_bytes(raw)
    reject(args.ref, "invalid LoongArch ALIGN size", "la-named-align.o")
    absolute = obj("abs", """
.globl _start, ptr
_start:
  la.abs $t0, total
  ld.w $a0, $t0, 0
  addi.d $a0, $a0, 10
  addi.d $a7, $zero, 93
  syscall 0
ptr:
  .dword total
  .word answer
""")
    image, syms = check("abs", [absolute, data])
    require(struct.unpack_from("<QI", image, at(image, syms["ptr"])) ==
            (syms["total"], syms["answer"]), "LoongArch data fields")
    print("LoongArch64 calls, branches, alignment, GOT pairs, data and compiler frames passed")


def kinds(path):
    data = Path(path).read_bytes()
    off = section(data, ".rela.text")
    [header] = named_sections(data, ".rela.text")
    size = struct.unpack_from("<Q", data, header + 32)[0]
    return [struct.unpack_from("<I", data, i+8)[0] for i in range(off, off+size, 24)]
