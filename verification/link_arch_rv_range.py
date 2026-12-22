"""Exercise RV64 branch expansion across JAL, AUIPC and absolute ranges."""

from pathlib import Path
import shutil
import struct

from link_arch_audit import audit_damage, stripped
from link_arch_riscv import b_delta, cb_delta, half, jal_delta, rv_object
from link_arch_tools import execute, reference, reject, signed, word
from link_reference_tools import at, require, run


def target(raw, pc, reg, rd, width):
    def w(i):
        return word(raw, pc+i)
    if width == 4:
        require(w(0) & 4095 == 0x6f + rd*128, "wrong JAL register")
        return pc + jal_delta(w(0))
    if width == 8:
        require(w(0) & 4095 == 0x17 + reg*128 and w(4) & 0xfffff == 0x67 + rd*128 + reg*32768,
                "wrong AUIPC/JALR registers")
        return pc + signed(w(0) >> 12, 20)*4096 + signed(w(4) >> 20, 12)
    require(width == 32 and w(0) == 0x0140006f and w(20) == 0x17 + reg*128 and
            w(24) & 0xfffff == 0x3003 + reg*32896 and w(28) == 0x67 + rd*128 + reg*32768,
            "wrong absolute branch sequence")
    slot = pc+20+signed(w(24) >> 20, 12)
    require(slot % 8 == 0 and pc+4 <= slot <= pc+12, "misaligned branch pointer")
    return struct.unpack_from("<Q", raw, at(raw, slot))[0]


def rv_ranges(args):
    base = 0x810000

    def check(name, dest, obj, *files, flag="--no-relax", reason="distant"):
        regions = sorted([(base, ".text"), (dest, ".finish")])
        layout = " ".join(f". = {addr}; {sec} : {{ *({sec}) }}" for addr, sec in regions)
        Path("rv-range.ld").write_text(f"SECTIONS {{ {layout} }}")
        inputs = [flag, "-T", "rv-range.ld", "--gc-sections", obj, *files]
        reject(args.ref, reason, *inputs)
        inputs.insert(0, "--extend-branches")
        image, labels = reference(args.ref, name, 243, inputs)
        Path("rv-range-stripped").write_bytes(stripped(image))
        run(args.ref, "--audit-stripped", "rv-range-stripped", *inputs)
        if qemu := shutil.which("qemu-riscv64"):
            execute(qemu, name, 42)
        return image, labels, inputs

    finish = rv_object(args, "range-finish", """
.section .finish,"ax",@progbits
.globl finish,trap
.type finish,@function
finish:
    li a7,93
    ecall
.type trap,@function
trap: ebreak
""")
    tests = rv_object(args, "range-test", """
.globl _start,first,second,stop,finish,trap
_start: li a0,42
first:
    .reloc ., R_RISCV_BRANCH, trap
    .word 0x00a51063
second:
    .reloc ., R_RISCV_RVC_BRANCH, finish
    .2byte 0xe101
stop: ebreak
""")
    for dest, width in [(0x410000, 8), (0x820000, 4), (0xc00000, 8), (0x90000000, 32)]:
        name = f"rv-range-{width}-{dest}"
        raw, syms, inputs = check(name, dest, tests, finish)
        a, b = syms["first"], syms["second"]
        first, second = word(raw, a), half(raw, b)
        require(first & 0x1fff07f == 0x00a50063 and b_delta(first) == 4+width and
                b == a+4+width, "lost BNE condition, operands or fallthrough")
        require(second & 0xe383 == 0xc101 and cb_delta(second) == 2+width and
                syms["stop"] == b+2+width, "lost C.BNEZ register or fallthrough")
        require(target(raw, a+4, 6, 0, width) == syms["trap"] and
                target(raw, b+2, 6, 0, width) == dest, "wrong extended targets")
        hits = [a, b, a+4, b+2]
        if width == 32:
            hits.extend([a+8, b+10, b+22, b+26, b+30])
        audit_damage(args.ref, inputs, raw, [at(raw, addr) for addr in hits])

    worker = rv_object(args, "range-worker", """
.section .finish,"ax",@progbits
.globl worker
worker:
    li a0,42
    ret
""")
    caller = rv_object(args, "range-call", """
.globl _start,again,worker
.type _start,@function
_start:
    .reloc ., R_RISCV_JAL, worker
    .word 0xef
again:
    li a7,93
    ecall
.size _start,.-_start
""")
    for dest, width in [(0xc00000, 8), (0x100000000, 32)]:
        raw, names, inputs = check(f"rv-call-{width}", dest, caller, worker, flag="--relax")
        pc = names["_start"]
        require(target(raw, pc, 1, 1, width) == dest and names["again"] == pc+width,
                "incorrect call or return address")
        audit_damage(args.ref, inputs, raw, [at(raw, pc+width-4)])

    narrow = rv_object(args, "range-cb", """
.globl _start,finish,site
_start: li a0,42
site:
    .reloc ., R_RISCV_RVC_BRANCH, finish
    .2byte 0xe101
""")
    raw, names, _ = check("rv-range-cb", base+1024, narrow, finish)
    pc = names["site"]
    require(word(raw, pc) & 0x1fff07f == 0x51063 and pc + b_delta(word(raw, pc)) == base+1024,
            "missed full-width BNE")
    jump = rv_object(args, "range-cj", """
.globl _start,finish,site
_start: li a0,42
site:
    .reloc ., R_RISCV_RVC_JUMP, finish
    .2byte 0xa001
""")
    raw, names, _ = check("rv-range-cj", base+8192, jump, finish)
    require(target(raw, names["site"], 0, 0, 4) == base+8192, "wrong widened C.J")
    for first in [True, False]:
        # A literal BNE x0,x0,+8 crosses the relocated branch. Growing
        # that branch in place would change the implicit target.
        crossing = rv_object(args, "range-raw", f"""
.globl _start,finish,implicit,site,after,endcode
    .space {0 if first else 64}
_start: li a0,42
implicit:
    .word 0x1463
site:
    .reloc ., R_RISCV_BRANCH, finish
    .word 0x63
after:
    ebreak
    .space {64 if first else 0}
endcode:
""")
        raw, names, inputs = check(f"rv-raw-{first}", 0x820000, crossing, finish)
        pc, orig = names["site"], names["implicit"]
        island = pc + b_delta(word(raw, pc))
        guard = island-4
        require(guard == (base if first else names["endcode"]) and
                target(raw, guard, 0, 0, 4) == guard+8 and
                target(raw, island, 0, 0, 4) == 0x820000, "incorrect guarded island")
        require(word(raw, orig) == 0x1463 and orig+8 == names["after"], "moved implicit edge")
        audit_damage(args.ref, inputs, raw, [at(raw, a) for a in [orig, pc, guard, island]])

    # The implicit edge spans the relocated branch. Neither end of this
    # contribution fits B-type reach. A guard outside the edge preserves
    # its displacement and the original condition on the relocated site.
    interior = rv_object(args, "range-interior", """
.globl _start,finish,implicit,site,after
    .space 8192
_start: li a0,42
implicit:
    .word 0x1463
site:
    .reloc ., R_RISCV_BRANCH, finish
    .word 0x63
after:
    ebreak
    .space 8192
""")
    raw, names, inputs = check("rv-interior", 0x820000, interior, finish)
    pc, orig = names["site"], names["implicit"]
    island = pc + b_delta(word(raw, pc))
    require(orig+8 == names["after"] and word(raw, orig) == 0x1463, "changed raw edge")
    require((island+4 <= orig or island-4 > names["after"]) and
            target(raw, island-4, 0, 0, 4) == island+4 and
            target(raw, island, 0, 0, 4) == names["finish"], "bad interior route")
    audit_damage(args.ref, inputs, raw, [at(raw, a) for a in [island-4, island, orig, pc]])

    mixed = rv_object(args, "range-mixed", """
.globl _start,begin,back,worker,aligned,saved
_start:
    call aligned
begin:
    .reloc ., R_RISCV_JAL, worker
    .word 0xef
back:
    li a7,93
    ecall
    .p2align 4
aligned: ret
saved: .dword .text+12
""")
    for flag, width in [("--relax", 4), ("--no-relax", 8)]:
        raw, names, _ = check("rv-mixed"+flag, 0xc00000, mixed, worker, flag=flag)
        value = struct.unpack_from("<Q", raw, at(raw, names["saved"]))[0]
        require(names["begin"] == names["_start"]+width and names["back"] == value and
                names["aligned"] % 16 == 0 and
                target(raw, names["back"]-8, 1, 1, 8) == 0xc00000,
                "lost ALIGN, section-relative addend or independent relaxation")

    pair = rv_object(args, "range-pair", """
.globl _start,worker,back
_start: call worker
back:
    li a7,93
    ecall
""")
    raw, names, _ = check("rv-far-pair", 0x100000000, pair, worker, reason="AUIPC out of range")
    require(names["back"] == base+32 and target(raw, base, 1, 1, 32) == 0x100000000,
            "incorrect far AUIPC/JALR replacement")
    untyped = rv_object(args, "range-tail", """
.globl _start,worker
_start:
    .reloc ., R_RISCV_JAL, worker
    .word 0x6f
""")
    reject(args.ref, "distant JAL", "--extend-branches", "-T", "rv-range.ld", untyped, worker)
    print("RV64 long conditional branches, calls, compressed jumps and aligned literal loads passed")
