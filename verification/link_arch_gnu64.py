"""Real GNU frame labels and PowerPC64 absolute TOC setup, when installed."""

from pathlib import Path
import shutil
import struct

from link_arch_audit import audit_damage, stripped
from link_arch_cross import program, worker, worker_source
from link_arch_frames import frame_section
from link_arch_virtual import power_virtual
from link_reference_tools import at, run, symbols


POWER = """
.abiversion 2
.globl _start, add
.type _start, @function
_start:
  addis 2, 12, .TOC.-_start@ha
  addi 2, 2, .TOC.-_start@l
.localentry _start, .-_start
  bl worker
  nop
  li 0, 1
  sc
.type add, @function
add:
  addi 3, 3, 2
  blr
"""

LOONG = """
.globl _start, add
_start:
  bl worker
  addi.d $a7, $zero, 93
  syscall 0
.type add, %function
add:
  addi.d $a0, $a0, 2
  jr $ra
"""

SLOT = """
.abiversion 2
.globl worker
.type worker, @function
worker:
  addis 2,12,.TOC.-worker@ha
  addi 2,2,.TOC.-worker@l
.localentry worker, .-worker
  addis 3,2,.Lslot@toc@ha
  ld 3,.Lslot@toc@l(3)
  lwa 3,0(3)
  blr
.section .toc,"aw",@progbits
.balign 8
.Lslot:
  .quad answer
.section .rodata,"a"
.globl answer
answer:
  .long 42
"""


def toc_pointer(args, gcc, ld, start):
    slot = "ppc-gnu-slot.o"
    run(gcc, "-c", "-x", "assembler", "-", "-o", slot, source=SLOT)
    for flag in ["--relax", "--no-relax", "--gc-sections"]:
        opts = [flag, start, slot]
        name = "ppc-toc-pointer" + flag
        image, syms = program(args, "ppc64le", 21, name, opts, gnu=ld)
        audit_damage(args.ref, opts, image, [at(image, syms[".TOC."]-32768+8)])
        linked = name + ".gnu"
        out = Path(linked).read_bytes()
        base = symbols(linked)["worker"][0]
        audit_damage(args.ref, opts, out, [at(out, base+i) for i in [0, 4, 8, 10, 12, 14]])
        phoff, = struct.unpack_from("<Q", out, 32)
        count, = struct.unpack_from("<H", out, 56)
        for h in range(phoff, phoff+56*count, 56):
            if (struct.unpack_from("<II", out, h) != (1, 6) or
                    struct.unpack_from("<QQ", out, h+32) != (0, 0)):
                continue
            # GNU ld deleted the word. Neither a different load nor
            # an input containing unrelated bytes can use this rule.
            audit_damage(args.ref, opts, out, [h+4, h+16, h+40])
            run(gcc, "-c", "-x", "assembler", "-", "-o", "ppc-gnu-extra.o",
                source=SLOT.replace(".quad answer", ".quad answer, 5"))
            Path("bare-toc").write_bytes(stripped(out))
            for mode, path in [("--audit", linked), ("--audit-stripped", "bare-toc")]:
                run(args.ref, mode, path, flag, start, "ppc-gnu-extra.o", failure="uncaught exception")


def aligned_relro(args, gcc, ld, start):
    # At the signed low limit the TOC base minus 32 KiB can be
    # the first data byte. That byte must still be checked as data.
    obj = "ppc-aligned.o"
    run(gcc, "-x", "assembler", "-c", "-", "-o", obj, source="""
.abiversion 2
.globl worker, answer
.type worker,@function
worker:
  addis 2,12,.TOC.-worker@ha
  addi 2,2,.TOC.-worker@l
.localentry worker,.-worker
  addis 5,2,answer@toc@ha
  nop
  addi 5,5,answer@toc@l
  lwz 3,0(5)
  blr
.section .data.rel.ro.answer,"aw",@progbits
.balign 8
answer:
  .long 42
  .space 252
""")
    opts = ["--gc-sections", start, obj]
    name = "ppc-aligned-relro"
    program(args, "ppc64le", 21, name, opts, gnu=ld)
    out = Path(name + ".gnu")
    data = out.read_bytes()
    labels = symbols(out)
    addr = labels["answer"][0]
    worker_pc = labels["worker"][0]
    audit_damage(args.ref, opts, data, [at(data, a) for a in
                 [addr, addr+7, addr+255, worker_pc+8, worker_pc+16, worker_pc+18]])


def gnu_cross(args):
    for target, qemu, machine, entry in [
        ("powerpc64le", "ppc64le", 21, POWER),
        ("loongarch64", "loongarch64", 258, LOONG),
    ]:
        prefix = target + "-linux-gnu-"
        gcc = shutil.which(prefix + "gcc") or shutil.which(prefix + "gcc-14")
        ld = shutil.which(prefix + "ld")
        if not gcc or not ld:
            print("Skipping", target, "GNU comparison without cross GCC and ld")
            continue
        start = target + "-gnu-start.o"
        run(gcc, "-c", "-x", "assembler", "-", "-o", start, source=entry)
        if machine == 21:
            toc_pointer(args, gcc, ld, start)
            aligned_relro(args, gcc, ld, start)
        if qemu in run(args.clang, "--print-targets"):
            if machine == 21:
                power_virtual(args, ld, start)
            clang_code = worker(args.clang, target, True)
            program(args, qemu, machine, target+"-gnu-clang-frame",
                    ["--gc-sections", start, clang_code], frame=True, gnu=ld)
        for variant in ["pic", "no-pic", "frame"]:
            frame = variant == "frame"
            stem = target + "-gnu-" + variant
            code = stem + ".o"
            run(gcc, "-O2", "-ffreestanding", "-fPIC" if variant == "pic" else "-fno-pic",
                "-fasynchronous-unwind-tables" if frame else "-fno-asynchronous-unwind-tables",
                "-c", "-x", "c", "-", "-o", code, source=worker_source(hidden=True))
            for mode in ["--relax", "--no-relax"]:
                path = stem + mode
                opts = [mode, start, code]
                program(args, qemu, machine, path, opts, frame=frame, gnu=ld)
                disk = Path(path + ".gnu").read_bytes()
                pc = struct.unpack_from("<Q", disk, 24)[0]
                if frame:
                    _, first, _ = frame_section(disk)
                    for off in [first+12, first+28, first+32]:
                        bad = bytearray(disk)
                        bad[off] ^= 1
                        Path("bad-frame").write_bytes(bad)
                        run(args.ref, "--audit", "bad-frame", *opts, failure="uncaught exception")
                else:
                    audit_damage(args.ref, opts, disk, [at(disk, pc), at(disk, pc+2), at(disk, pc+4)])
        print(target, "GCC cross-object calls, PIC, unwind tables and GNU ld audits passed")
