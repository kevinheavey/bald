"""Execute RV64 calls returning across newly opened alignment gaps."""

from pathlib import Path
import shutil

from link_arch_audit import audit_damage, stripped
from link_arch_riscv import half, jal_delta, rv_object
from link_arch_tools import execute, reference, word
from link_reference_tools import at, require, run


def rv_returns(args):
    base = 0x810000

    def obj(name, section, code):
        return rv_object(args, "return-"+name, f'.section .{section},"ax",@progbits\n'+code)

    worker = obj("worker", "dest", """
.globl worker
.type worker,@function
worker: li a0,42
        ret
""")

    def check(name, start, align, dest, width, gap, *flags, test=False, chained=False):
        resume = obj("resume"+name, "resume", f"""
.option norelax
.balign {align}
.globl resume
resume:
    {"li a0,42" if test else ""}
    li a7,93
    ecall
""")
        Path("rv-return.ld").write_text(f"""SECTIONS {{
    . = {base}; .text : {{ *(.caller) *(.extra) *(.resume) }}
    . = {dest}; .dest : {{ *(.dest) }}
}}""")
        files = [resume, worker, start]
        if chained:
            files.append(obj("extra", "extra", ".option norvc\nnop\nnop"))
        inputs = ["-T", "rv-return.ld", *flags, *files]
        path = "rv-return-"+name
        image, syms = reference(args.ref, path, 243, inputs)
        Path("rv-return-bare").write_bytes(stripped(image))
        run(args.ref, "--audit-stripped", "rv-return-bare", *inputs)
        pc = syms["site"] + width + (8 if chained else 0)
        require(syms["resume"] == pc+gap, (name, "wrong gap", pc, syms))
        if gap == 2:
            require(half(image, pc) == 1, "expected C.NOP")
        elif gap == 4:
            require(word(image, pc) == 0x13, "expected NOP")
        elif gap:
            w = word(image, pc)
            require(w & 4095 == 0x6f and pc+jal_delta(w) == syms["resume"],
                    "expected a jump preserving all registers")
        if gap:
            audit_damage(args.ref, inputs, image, [at(image, pc), at(image, pc+1)])
        if qemu := shutil.which("qemu-riscv64"):
            execute(qemu, path, 42)

    short = obj("short", "caller", """
.option norvc
.globl _start,site,worker
_start:
site: call worker
""")
    check("relax", short, 8, base+65536, 4, 4, "--relax")
    check("keep", short, 8, base+65536, 8, 0, "--no-relax")
    check("chain", short, 16, base+65536, 4, 4, "--relax", chained=True)

    # Keeping the original call is the only feasible assignment.
    # A linker-script address cannot be treated as alignment padding.
    pin = obj("pin", "pin", """
.option norvc
.globl resume
resume: li a7,93
        ecall
""")
    Path("rv-pinned.ld").write_text("""SECTIONS {
    . = 0x810000; .caller : { *(.caller) }
    . = 0x810008; .pin : { *(.pin) }
    . = 0x820000; .dest : { *(.dest) }
}""")
    opts = ["--relax", "-T", "rv-pinned.ld", short, pin, worker]
    raw, syms = reference(args.ref, "rv-pinned", 243, opts)
    require(word(raw, syms["site"]) % 128 == 0x17, "call lost its pinned return")
    if qemu := shutil.which("qemu-riscv64"):
        execute(qemu, "rv-pinned", 42)

    compressed = obj("compact", "caller", """
.option rvc
.globl _start,site,worker
_start: c.li a0,0
site:
    .reloc ., R_RISCV_RVC_BRANCH, worker
    .2byte 0xe101
""")
    check("half", compressed, 4, base+1024, 4, 2, "--extend-branches", test=True)

    for prefix, chained in [(12, False), (4, True)]:
        caller = obj("long"+str(prefix), "caller", f"""
.option norvc
.globl _start,site,worker
_start:
    .rept {prefix//4}
    nop
    .endr
site:
    .reloc ., R_RISCV_JAL, worker
    .word 0xef
""")
        for dest, width, gap in [(0xc00000, 8, 12), (0x100000000, 32, 4)]:
            check(f"{prefix}-{width}", caller, 16, dest, width, gap,
                  "--extend-branches", chained=chained)
    print("RV64 call returns and untaken tests across new alignment gaps passed")
