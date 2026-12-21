"""Check RV64 width selection across local ISA changes and short ALIGN reservations."""

from pathlib import Path
import shutil

from link_arch_audit import stripped
from link_arch_riscv import half, rv_object
from link_arch_tools import execute, reference, word
from link_reference_tools import require, run


def regions(args):
    qemu = shutil.which("qemu-riscv64")

    def check_bald(name, inputs):
        if not args.bald:
            return
        run(args.bald, "-static", "-o", name, *inputs)
        run(args.ref, "--audit", name, *inputs)
        Path("isa-stripped").write_bytes(stripped(Path(name).read_bytes()))
        run(args.ref, "--audit-stripped", "isa-stripped", *inputs)
        if qemu:
            execute(qemu, name, 42)

    # The ISA marker names are specified explicitly because not all
    # Clang versions emit the mapping symbols for .option norvc.
    source = """
.text
.globl _start,plain,compressed,compact
_start: tail destination
$xrv64i2p1_m2p0_a2p1_zicsr2p0:
plain: tail destination
$xrv64i2p1_m2p0_a2p1_zca1p0:
compressed: tail destination
$xrv64imac:
compact: tail destination
destination:
    li a0,42
    li a7,93
    ecall
"""
    obj = rv_object(args, "isa", source)
    image, labels = reference(args.ref, "isa", 243, [obj])
    pc = labels["_start"]
    require([labels[s] - pc for s in ["plain", "compressed", "compact", "destination"]]
            == [2, 6, 8, 10], "stale RVC mode across ISA changes")
    require(word(image, pc+2) & 0xfff == 0x6f and
            all(half(image, pc+i) & 0xe003 == 0xa001 for i in (0, 6, 8)), "C.J or JAL")
    if qemu:
        execute(qemu, "isa", 42)
    check_bald("isa.bald", [obj])
    free = rv_object(args, "isa-free", source.replace("zicsr2p0", "c2p0"))
    run(args.ref, "-o", "isa-free", free)
    run(args.ref, "--audit", "isa-free", obj, failure="uncaught exception")
    run(args.ref, "--audit-stripped", "isa-free", obj, failure="uncaught exception")

    # GNU as reserves only four bytes at the second ALIGN. Shortening
    # the tail to two bytes would require six. Without a mapping symbol
    # this exercises a retry, and the earlier ALIGN still needs deleting.
    # Set the section alignment without a third reservation at offset
    # zero, which Clang 18 would otherwise add before the entry label.
    alignment = """
.text
.option push
.option norelax
.p2align 3
.option pop
.globl _start,edge,foo
_start:
    c.nop
    c.nop
    .reloc .,R_RISCV_ALIGN,2
    .2byte 1
$xrv64i2p0_m2p0_a2p0_zicsr2p0:
    .option norvc
    add a0,a1,a2
edge:
    tail foo
    .reloc .,R_RISCV_ALIGN,4
    .4byte 19
foo:
    li a0,42
    li a7,93
    ecall
"""
    marker = "$xrv64i2p0_m2p0_a2p0_zicsr2p0:"
    for mode, code in [("mapped", alignment), ("unmarked", alignment.replace(marker, ""))]:
        obj = rv_object(args, mode, code)
        image, labels = reference(args.ref, mode, 243, [obj])
        edge = labels["edge"]
        require(edge == labels["_start"]+8 and labels["foo"] == edge+8 and
                word(image, edge) & 0xfff == 0x6f and word(image, edge+4) == 0x13,
                "wrong call or padding for a short ALIGN reservation")
        if qemu:
            execute(qemu, mode, 42)
        check_bald(mode+".bald", [obj])
    print("RV64 local ISA restrictions, C and Zca restores, and ALIGN retries passed")
