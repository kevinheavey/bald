"""Check literal and relocatable RV64 unwind ranges across long transfers."""

from pathlib import Path
import shutil

from link_arch_audit import audit_damage, stripped
from link_arch_frames import functions, read_frames
from link_arch_riscv import rv_object
from link_arch_rv_range import target
from link_arch_tools import execute, reference
from link_reference_tools import at, require, run


def rv_frame_ranges(args):
    dest = rv_object(args, "frame-dest", """
.section .finish,"ax",@progbits
.globl worker,helper
.type worker,@function
worker: li a0,42
        ret
helper: ret
""")
    dynamic = rv_object(args, "frame-grow", """
.option norvc
.globl _start,back,worker
.type _start,@function
_start:
.cfi_startproc
    addi sp,sp,-16
.cfi_def_cfa_offset 16
    call worker
back:
    addi sp,sp,16
.cfi_def_cfa_offset 0
    li a7,93
    ecall
.cfi_endproc
.size _start,.-_start
""", "-mrelax")

    def fixed(mixed):
        # The helper has no function type. It must use an inline call,
        # while the covered JAL in the very same section needs an island.
        first = ".reloc ., R_RISCV_JAL, helper\n.word 0xef" if mixed else ""
        return rv_object(args, f"frame-locked-{mixed}", f"""
.option norvc
.globl _start,covered,worker,helper,back
_start:
    {first}
.type covered,@function
covered:
.Lfunc:
    .reloc ., R_RISCV_JAL, worker
    .word 0xef
back:
    li a7,93
    ecall
.size covered,.-covered
.section .eh_frame,"a",@progbits
.p2align 3
.long 16,0
.byte 1,0x7a,0x52,0,1,0x78,1,1,0x1b,12,2,0
.long 16,24
.reloc ., R_RISCV_32_PCREL, .Lfunc
.long 0,12,0
""")

    callers = [fixed(False), fixed(True), dynamic]
    for addr, width in [(0xc00000, 8), (0x100000000, 32)]:
        Path("rv-frame.ld").write_text(f"""SECTIONS {{
  . = 0x810000; .text : {{ *(.text) }}
  . = 0x830000; .eh_frame : {{ *(.eh_frame) }}
  . = {addr}; .finish : {{ *(.finish) }}
}}""")
        for i, caller in enumerate(callers):
            for mode in ["--relax", "--no-relax"]:
                name = f"rv-frame-range-{width}-{i}{mode}"
                opts = ["--extend-branches", mode, "-T", "rv-frame.ld", "--gc-sections", caller, dest]
                image, labels = reference(args.ref, name, 243, opts)
                Path("rv-frame-bare").write_bytes(stripped(image))
                run(args.ref, "--audit-stripped", "rv-frame-bare", *opts)
                if qemu := shutil.which("qemu-riscv64"):
                    execute(qemu, name, 42)
                pc, size = functions(image)["covered" if i < 2 else "_start"]
                length, pos, cfa = read_frames(image)[pc]
                require(length == size, (name, "wrong frame length", size, length))
                if i < 2:
                    island = target(image, pc, 0, 1, 4)
                    require(size == 12 and labels["back"] == pc+4 and
                            target(image, island, 6, 0, width) == addr, "stale fixed frame")
                    if i == 1:
                        require(pc == labels["_start"]+width and
                                target(image, pc-width, 1, 1, width) == labels["helper"],
                                "lost inline call before fixed range")
                else:
                    require(size == width+16 and labels["back"] == pc+4+width and
                            bytes([64+width+4, 14, 0]) in cfa, "stale relocatable CFA advance")
                audit_damage(args.ref, opts, image, [at(image, pc), pos+8, pos+12])
    print("RV64 fixed and relocatable frame ranges across mixed branch extensions passed")
