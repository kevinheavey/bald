"""RV64 instruction scheduling around the address of an optional function."""

import shutil

from link_arch_audit import audit_damage
from link_arch_cross import program
from link_arch_riscv import rv_object
from link_arch_tools import reference
from link_reference_tools import at, require


def arithmetic(args):
    # GCC -O2 can schedule ADDW between the two address relocations.
    source = """
.weak optional
.globl _start,high,step,low
_start:
    li a5,40
    li a0,2
high: lui a4,%hi(optional)
step: {step}
low:  addi a4,a4,%lo(optional)
    add a0,a5,a4
    li a7,93
    ecall
"""
    gnu = shutil.which("riscv64-linux-gnu-ld")
    for arch, op, size in [("rv64im", "addw a5,a5,a0", 4), ("rv64imac", "c.addw a5,a0", 2)]:
        name = "arithmetic-" + arch
        obj = rv_object(args, name, source.format(step=op), "-march=" + arch, "-mabi=lp64")
        for flag in ["--relax", "--no-relax"]:
            inputs = [flag, obj]
            data, syms = program(args, "riscv64", 243, name+flag, inputs, gnu=gnu)
            high, step, low = (syms[k] for k in ["high", "step", "low"])
            require(step-high == (0 if flag == "--relax" else 4) and low-step == size, name)
            audit_damage(args.ref, inputs, data, [at(data, step), at(data, low-1), at(data, low)])
    for i, op in enumerate(["addw a5,a4,a0", "addw a5,a0,a4", "addw a4,a5,a0",
                            "c.addw a5,a4", "c.addw a4,a5", "c.mv a4,a0",
                            "sub gp,a5,a0", "addi a5,a4,1", "c.jr a5"]):
        name = f"keep-arithmetic-{i}"
        obj = rv_object(args, name, source.format(step=op), "-march=rv64imac", "-mabi=lp64")
        _, syms = reference(args.ref, name, 243, [obj])
        require(syms["step"] == syms["high"]+4, ("unsafe deletion", op))
