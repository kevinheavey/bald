"""RV64 instruction scheduling around the address of an optional function."""

from itertools import product
import shutil

from link_arch_audit import audit_damage
from link_arch_cross import program
from link_arch_riscv import rv_object
from link_arch_tools import reference
from link_reference_tools import at, require, run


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


LOOP = """
.weak optional
.globl _start,answer,high,top,restore,low,again
_start:
    call answer
    li a7,93
    ecall
.type answer,@function
answer:
    addi sp,sp,-48
    sd s0,16(sp)
    sd s1,24(sp)
    sd s2,32(sp)
    sd s3,0(sp)
    sd ra,8(sp)
    li s0,0
    li s1,36
    li s2,4
high: lui s3,%hi(optional)
top: blt s0,s2,low
restore: ld s3,0(sp)
    ld ra,8(sp)
    mv a0,s1
    ld s0,16(sp)
    ld s1,24(sp)
    ld s2,32(sp)
    addi sp,sp,48
    ret
low: addi a5,s3,%lo(optional)
    mv a0,s0
    beqz a5,again
    call optional
again: addw s1,s1,a0
    addiw s0,s0,1
    j top
.size answer,.-answer
"""


def loops(args):
    # With the upper hoisted above the loop, both the first test and
    # subsequent iterations use the same saved register. The other
    # arm of BLT restores it and returns before the low instruction.
    gnu = shutil.which("riscv64-linux-gnu-ld")
    for arch in ["rv64im", "rv64imac"]:
        flags = ["-march=" + arch, "-mabi=lp64"]
        obj = rv_object(args, "loop-" + arch, LOOP, *flags)
        present = rv_object(args, "loop-defined-" + arch, """
.globl optional
optional: addiw a0,a0,1
    ret
""", *flags)
        for flag, extra in [("--relax", []), ("--no-relax", []), ("--relax", [present])]:
            name = f"loop-{arch}{flag}-{len(extra)}"
            inputs = [flag, obj, *extra]
            data, syms = program(args, "riscv64", 243, name, inputs, gnu=gnu,
                                 expected=46 if extra else 42)
            dropped = flag == "--relax" and not extra
            require(syms["top"]-syms["high"] == (0 if dropped else 4), name)
            if dropped:
                audit_damage(args.ref, inputs, data,
                             [at(data, syms[k]) for k in ["top", "low", "again", "restore"]])

    # A loop back edge is allowed. An entry that bypasses the upper,
    # an unchecked use of the register or an unverified exit is not.
    for i, bad in enumerate([
        LOOP.replace("addw s1,s1,a0", "addw s1,s1,s3"),
        LOOP.replace("addw s1,s1,a0", "mv s3,a0"),
        LOOP.replace("blt s0,s2", "blt s3,s2"),
        LOOP.replace("ld s3,0(sp)", "ld s2,0(sp)"),
        LOOP.replace("    ret", "    nop"),
        LOOP.replace("high:", "    .word 0x0080006f\nhigh:"),
        LOOP + ".data\n.quad low\n",
        LOOP + ".type low,@function\n",
        LOOP + "    j low\n",
        LOOP + "    j again\n",
        # No relocation. Re-enter the loop at the final back edge.
        LOOP + "    .word 0xffdff06f\n",
    ]):
        name = f"unsafe-loop-{i}"
        obj = rv_object(args, name, bad, "-march=rv64imac", "-mabi=lp64")
        _, syms = reference(args.ref, name, 243, [obj])
        require(syms["top"] == syms["high"]+4, ("removed live upper", name))


def scheduled_guards(gcc, compare):
    # A nonconstant input keeps the compiler from folding the loop or
    # doing the arithmetic at the call site. Expected results use n=13.
    declarations = """
extern int f(int) __attribute__((weak));
extern int g(int) __attribute__((weak));
extern int other(int);
"""
    variants = [
        ("return f ? f(n)+n : n+29;", 42, 27),
        ("int z = n*17+3; return (f ? f(z) : z)-n;", 211, 212),
        ("return (f ? f(n) : n) + (g ? g(n) : 29);", 42, 28),
        ("int z = other(n); if (f) z += f(n); return z;", 42, 56),
        ("int z = f ? f(n) : 29; return z+other(n);", 71, 56),
        ("if (f && n>0) return f(n); return 42;", 42, 14),
        ("int z = 0; for (int i=0; i<n; ++i) z += f ? f(i) : i; return z;", 78, 91),
        ("int z = n; if (f) z = f(n); if (g) z -= g(n); return z+29;", 42, 29),
    ]
    for isa, opt, frame in product(["rv64g", "rv64gc"], ["1", "2", "s"], [False, True]):
        cc = [gcc, "-march="+isa, "-mabi=lp64d", "-O"+opt, "-ffreestanding",
              "-fno-pic", "-mcmodel=medlow", "-c"]
        cc += (["-fasynchronous-unwind-tables", "-funwind-tables"] if frame else
               ["-fno-asynchronous-unwind-tables", "-fno-unwind-tables"])
        run(*cc, "-x", "assembler", "-o", "start.o", "-", source="""
.globl _start
_start:
    li a0,13
    call worker
    li a7,93
    ecall
""")
        run(*cc, "-x", "c", "-o", "other.o", "-", source="int other(int n) {return n+29;}\n")
        run(*cc, "-x", "c", "-o", "defs.o", "-",
            source="int f(int n) {return n+1;} int g(int n) {return n+1;}\n")
        for i, (body, missing, defined) in enumerate(variants):
            name = f"{isa}-O{opt}-frames-{frame}-{i}"
            source = declarations + "int worker(int n) {" + body + "}\n"
            run(*cc, "-x", "c", "-o", "worker.o", "-", source=source)
            files = ["--gc-sections", "start.o", "worker.o", "other.o"]
            compare(name+"-missing", files, frame=frame, expected=missing)
            compare(name+"-defined", [*files, "defs.o"], frame=frame, expected=defined)
