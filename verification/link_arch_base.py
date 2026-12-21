"""Check relaxation to x0 and gp at signed limits and with multiple low users."""

from pathlib import Path
import shutil

from link_arch_audit import audit_damage, stripped
from link_arch_riscv import rv_object
from link_arch_tools import execute, reference, signed, word
from link_reference_tools import at, require, run


def integer(args, name, code):
    # Keep the 32-bit fallback distinct from an optional C.LUI.
    return rv_object(args, name, code, "-march=rv64i", "-mabi=lp64")


def limits(args, qemu):
    source = integer(args, "small-address", """
.globl _start, low, stop
.type _start,@function
_start: lui a0,%hi(amount)
low:    addi a0,a0,%lo(amount)
stop:   li a7,93
        ecall
.size _start, .-_start
""")
    for reg, base, flags in [(0, 0, []), (3, 0x700000, ["--relax-gp", "--defsym=__global_pointer$=0x700000"])]:
        for delta in [-2049, -2048, -1, 0, 42, 2047, 2048]:
            name = f"base-{reg}-{delta}"
            value = (base + delta) % (1 << 64)
            inputs = [*flags, source, f"--defsym=amount={value}"]
            image, syms = reference(args.ref, name, 243, inputs)
            pc, low = syms["_start"], syms["low"]
            short = -2048 <= delta < 2048
            require((low - pc, syms["stop"] - low) == (0 if short else 4, 4), name)
            op = word(image, low)
            if short:
                require(op & 0xfffff == 0x513 + reg * 32768 and signed(op >> 20, 12) == delta,
                        "wrong register or signed immediate")
            else:
                require(word(image, pc) & 0xfff == 0x537 and (op >> 15 & 31) == 10, "lost LUI")
            if reg == 0 and qemu:
                execute(qemu, name, delta % 256)
            if short:
                run(args.ref, "--audit", name, "--no-relax", *inputs, failure="uncaught exception")
    inputs = ["--no-relax", source, "--defsym=amount=42"]
    _, syms = reference(args.ref, "small-unrelaxed", 243, inputs)
    require(syms["low"] == syms["_start"]+4, "ignored --no-relax")
    for n, extra in enumerate([".option norelax", "nop", ".globl middle\n.set middle,_start+2"]):
        obj = integer(args, "guard", f"""
.globl _start, low
_start: lui a0,%hi(amount)
{extra}
low:    addi a0,a0,%lo(amount)
""")
        image, syms = reference(args.ref, f"guard-{n}", 243, [obj, "--defsym=amount=42"])
        require(word(image, syms["_start"]) & 127 == 0x37, "unpaired or pinned LUI removed")


def multi(args, qemu):
    for name, high, low in [("absolute", "lui t1,%hi(item)", "%lo(item)"),
                            ("pc", "auipc t1,%pcrel_hi(item)", "%pcrel_lo(upper)")]:
        source = f"""
.globl _start, upper, lower, stop
_start:
.option push
.option norelax
    lla gp,__global_pointer$
.option pop
    li t0,42
upper: {high}
lower: sw t0,{low}(t1)
       lw t1,{low}(t1)
stop:  mv a0,t1
       li a7,93
       ecall
.data
.globl __global_pointer$, item
__global_pointer$: .word 0
item: .word 0
"""
        obj = integer(args, name + "-multi", source)
        for mode, opts in [("on", ["--relax-gp"]), ("off", []),
                           ("disabled", ["--relax-gp", "--no-relax"]),
                           ("last", ["--relax-gp", "--no-relax-gp"])]:
            inputs = [*opts, obj]
            path = f"gp-{name}-{mode}"
            image, syms = reference(args.ref, path, 243, inputs)
            pc, lo, stop = syms["upper"], syms["lower"], syms["stop"]
            require((lo - pc, stop - lo) == (0 if mode == "on" else 4, 8), path)
            if mode == "on":
                require((word(image, lo), word(image, lo+4)) == (0x0051a223, 0x0041a303),
                        "store or load lost its registers or +4 offset")
                Path("gp-stripped").write_bytes(stripped(image))
                run(args.ref, "--audit-stripped", "gp-stripped", *inputs)
                audit_damage(args.ref, inputs, image, [at(image, lo)+2, at(image, lo+4)+2])
                run(args.ref, "--audit", path, obj, failure="uncaught exception")
                for linker, tool in [("bald", args.bald), ("lld", args.lld)]:
                    if tool:
                        other = path + "." + linker
                        run(tool, "-static", "-o", other, *inputs)
                        run(args.ref, "--audit", other, *inputs)
                        if qemu:
                            execute(qemu, other, 42)
            if qemu:
                execute(qemu, path, 42)

        for n, bad in enumerate([source.replace("sw t0,", "sw t1,"),
                                 source.replace("lw t1,", "lw t2,"),
                                 source.replace("lw t1,", "nop\n       lw t1,")]):
            obj = integer(args, "pinned-group", bad)
            _, syms = reference(args.ref, f"gp-keep-{name}-{n}", 243, ["--relax-gp", obj])
            require(syms["lower"] == syms["upper"]+4, "unsafe upper deletion")


def bases(args):
    qemu = shutil.which("qemu-riscv64")
    limits(args, qemu)
    multi(args, qemu)
    print("RISC-V x0 and gp relaxation, signed limits and multiple low users passed")
