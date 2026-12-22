"""Compare actual RV64 load extents across legal section orders."""

from itertools import permutations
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
    # Enumerate the aligned offsets independently. This example also
    # crosses a page boundary, so the winning order shortens the file.
    parts = [(3, 512), (1025, 4096), (63, 32), (1300, 2048)]

    def pack(order):
        stop = 0
        offsets = [0]*len(parts)
        for index in order:
            length, align = parts[index]
            offsets[index] = (stop+align-1)//align*align
            stop = offsets[index]+length
        return stop, offsets

    choices = [pack(order) for order in permutations(range(len(parts)))]
    minimum = min(size for size, _ in choices)
    sections = "".join(f"""
.section .data.item{i},"aw",@progbits
.globl item{i}
.balign {align}
item{i}: .fill {size},1,{i+1}
""" for i, (size, align) in enumerate(parts))
    obj = rv_object(args, "layout-permute", """
.globl _start
_start:
    li a0,42
    li a7,93
    ecall
""" + sections)
    baseline, _ = reference(args.ref, "layout-order", 243, [obj])
    packed, labels = reference(args.ref, "layout-permuted", 243, ["--optimize-layout", obj])
    locations = [labels[f"item{i}"] for i in range(len(parts))]
    offsets = [addr-min(locations) for addr in locations]
    require((minimum, offsets) in choices and len(packed) + 4096 <= len(baseline),
            ("missed best data order", minimum, offsets))
    for i, (addr, (size, align)) in enumerate(zip(locations, parts)):
        start = at(packed, addr)
        require(addr % align == 0 and packed[start:start+size] == bytes([i+1])*size,
                "lost alignment or contents of permuted section")
    if qemu := shutil.which("qemu-riscv64"):
        execute(qemu, "layout-permuted", 42)

    # AUIPC without a relocation reaches the original first data byte
    # one page beyond the entry. Reordering only the data would break it.
    raw = rv_object(args, "layout-fixed", """
.globl _start,first,second
_start:
    .word 0x00001597
    lbu a0,0(a1)
    li a7,93
    ecall
.section .data.first,"aw",@progbits
first: .byte 42
.section .data.second,"aw",@progbits
.p2align 10
second: .byte 7
""")
    for flag in ([], ["--optimize-layout"]):
        name = "layout-raw" + str(len(flag))
        _, labels = reference(args.ref, name, 243, [*flag, raw])
        require(labels["first"] == labels["_start"] + 4096, "moved a raw AUIPC target")
        if qemu := shutil.which("qemu-riscv64"):
            execute(qemu, name, 42)

    # Swapping two terminal functions would reduce padding but open
    # a two-byte hole between the two fixed parts of the entry path.
    fall = rv_object(args, "layout-adjacent", """
.option norelax
.globl _start,finish,early,late
.section .text.early,"ax",@progbits
.type early,@function
early: .word 0x00008067
.section .text.entry,"ax",@progbits
.p2align 1
_start: .word 0x02a00513
.section .text.stop,"ax",@progbits
.p2align 3
.type finish,@function
finish:
    li a7,93
    ecall
    ret
.section .text.late,"ax",@progbits
.p2align 6
.type late,@function
late: .2byte 0x8082
""")
    _, labels = reference(args.ref, "layout-path", 243, ["--optimize-layout", fall])
    require(labels["finish"] == labels["_start"] + 4, "split a fallthrough path")
    if qemu := shutil.which("qemu-riscv64"):
        execute(qemu, "layout-path", 42)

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
