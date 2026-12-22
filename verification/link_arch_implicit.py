"""Fixed RV64 transfers crossing a hinted jump, padding or a rebased low."""

from pathlib import Path
import shutil

from link_arch_audit import stripped
from link_arch_cross import program
from link_arch_riscv import rv_object
from link_arch_tools import execute, reference
from link_reference_tools import at, require, run


def implicit_jumps(args):
    # LLVM can emit a fixed inverted condition over a hinted JAL.
    # Shortening that jump skips the first instruction after it.
    text = """
.globl _start,gate,jump,after,invoke,resume,fail
_start:
    li a0,0
gate: {test}
jump:
    .reloc ., R_RISCV_JAL,fail
    .reloc ., R_RISCV_RELAX,0
    .word 0x6f
after:
    c.addi a0,1
invoke: call finish
resume:
    li a7,93
    ecall
finish:
    addi a0,a0,41
    ret
fail:
    li a0,99
    li a7,93
    ecall
"""
    flags = ["-march=rv64imac", "-mabi=lp64"]
    gnu = shutil.which("riscv64-linux-gnu-ld")
    for name, size, test in [("beq", 4, 0x463), ("jal", 4, 0x80006f),
                             ("beqz", 2, 0xc119), ("j", 2, 0xa019)]:
        directive = ".word " if size == 4 else ".2byte "
        source = text.format(test=directive+hex(test))
        obj = rv_object(args, "skip-"+name, source, *flags)
        for flag in ["--relax", "--no-relax"]:
            inputs = [flag, obj]
            _, syms = program(args, "riscv64", 243, "skip-"+name+flag, inputs, gnu=gnu)
            require(syms["after"]-syms["jump"] == 4, "moved fixed target")
            require(syms["resume"]-syms["invoke"] == (4 if flag == "--relax" else 8),
                    "disabled independent call relaxation")

        # Obtain an otherwise valid layout by replacing the fixed
        # branch with a NOP. Restore just the input branch bytes.
        nop = rv_object(args, "allow-"+name, text.format(test=directive+("19" if size == 4 else "1")),
                        *flags)
        raw, syms = reference(args.ref, "allow-"+name, 243, [nop])
        require(syms["after"]-syms["jump"] == 2, "expected C.J without a fixed test")
        damaged = bytearray(raw)
        off = at(raw, syms["gate"])
        damaged[off:off+size] = test.to_bytes(size, "little")
        for mode, data in [("--audit", damaged), ("--audit-stripped", stripped(damaged))]:
            Path("bad-skip").write_bytes(data)
            run(args.ref, mode, "bad-skip", obj, failure="uncaught exception")

    # A backward branch crosses the same kind of edit. Force the
    # displacement without giving the linker a branch relocation.
    obj = rv_object(args, "backward", """
.globl _start,landing,back,tail_,stop
landing:
    c.addi a0,1
    li a7,93
    ecall
tail_: tail landing
stop:
_start:
    li a0,41
back:
    .word 0xfebff06f
""", *flags)
    _, syms = reference(args.ref, "rv-backward", 243, [obj])
    require(syms["back"]-syms["landing"] == 22 and syms["stop"]-syms["tail_"] == 8,
            "shortened instruction on a fixed backward path")
    if qemu := shutil.which("qemu-riscv64"):
        execute(qemu, "rv-backward", 42)

    # The earlier call lies outside the branch's span. A short
    # call would shrink the intervening ALIGN from six to two bytes.
    obj = rv_object(args, "padding-skip", """
.text
.option norelax
.p2align 3
.option relax
.globl _start,gate,pad,after
_start: call seed
    .2byte 1,1,1
gate: .word 0x563
pad: .reloc .,R_RISCV_ALIGN,6
    .2byte 1,1,1
after: addi a0,a0,41
    li a7,93
    ecall
seed: li a0,1
    ret
""", *flags)
    data, syms = reference(args.ref, "padding-skip", 243, [obj])
    require(syms["gate"]-syms["_start"] == 14 and syms["after"]-syms["pad"] == 6,
            "failed to restore a call before fixed padding")
    Path("padding-bare").write_bytes(stripped(data))
    run(args.ref, "--audit-stripped", "padding-bare", obj)
    if qemu := shutil.which("qemu-riscv64"):
        execute(qemu, "padding-skip", 42)

    # The jump and its target both move by the same amount when
    # removing the high. The raw back edge still enters the low with
    # a different register value. Checking only distances would fail.
    obj = rv_object(args, "bypass", """
.globl _start,high,low
_start:
    li a0,16
    j gate
high: lui a0,%hi(amount)
low: addi a0,a0,%lo(amount)
    li a7,93
    ecall
gate: .word 0xff5ff06f
""", "-march=rv64im", "-mabi=lp64")
    _, syms = reference(args.ref, "bypass", 243, [obj, "--defsym=amount=26"])
    require(syms["low"]-syms["high"] == 4, "removed bypassed LUI")
    if qemu := shutil.which("qemu-riscv64"):
        execute(qemu, "bypass", 42)
    print("RV64 fixed forward and backward transfers and rebased entries passed")
