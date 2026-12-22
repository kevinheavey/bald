"""Compare actual RV64 load extents across legal section orders."""

from pathlib import Path
import shutil

from link_arch_audit import audit_damage, stripped
from link_arch_riscv import b_delta, rv_object
from link_arch_tools import execute, reference, word
from link_reference_tools import at, require, run


def layout_search(args):
    source = rv_object(args, "layout-search", """
.globl _start,small,wide
_start:
    lla a1,small
    lla a2,wide
    lbu a0,0(a1)
    lbu a2,0(a2)
    add a0,a0,a2
    li a7,93
    ecall
.section .data.small,"aw",@progbits
small: .byte 10
.section .data.wide,"aw",@progbits
.p2align 10
wide: .byte 32
""")
    default, before = reference(args.ref, "layout-baseline", 243, [source])
    opts = ["--optimize-layout", source]
    image, after = reference(args.ref, "layout-small", 243, opts)
    require(before["wide"] - before["small"] == 1024 and
            after["small"] - after["wide"] == 1 and after["wide"] % 1024 == 0 and
            len(image) <= len(default), "missed inter-section padding")
    Path("layout-bare").write_bytes(stripped(image))
    run(args.ref, "--audit-stripped", "layout-bare", *opts)
    audit_damage(args.ref, opts, image, [at(image, after[k]) for k in ("small", "wide")])
    if qemu := shutil.which("qemu-riscv64"):
        execute(qemu, "layout-small", 42)
    code = rv_object(args, "layout-functions", """
.section .text.caller,"ax",@progbits
.globl _start,site,padding,finish
.type _start,@function
_start:
    li a0,42
site:
    .reloc ., R_RISCV_BRANCH, finish
    .word 0x63
    ebreak
    ret
.section .text.space,"ax",@progbits
.type padding,@function
padding:
    .space 4096
    ret
.section .text.finish,"ax",@progbits
.type finish,@function
finish:
    li a7,93
    ecall
    ret
""")
    opts = ["--extend-branches", "--no-relax", code]
    baseline, original = reference(args.ref, "layout-extended", 243, opts)
    opts.insert(0, "--optimize-layout")
    packed, chosen = reference(args.ref, "layout-direct", 243, opts)
    pc = chosen["site"]
    require(original["finish"] - original["site"] >= 4096 and
            word(baseline, original["site"]) & 0x7000 == 0x1000, "expected inverted test")
    require(word(packed, pc) & 0x707f == 0x63 and
            pc + b_delta(word(packed, pc)) == chosen["finish"], "missed direct branch")
    if qemu := shutil.which("qemu-riscv64"):
        execute(qemu, "layout-direct", 42)
    print("RV64 packed layout search and aligned data placement passed")
