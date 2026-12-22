"""Check relaxation to x0 and gp at signed limits and with multiple low users."""

from pathlib import Path
import shutil

from link_arch_audit import audit_damage, stripped
from link_arch_frames import functions, read_frames
from link_arch_riscv import rv_object
from link_arch_schedule import arithmetic, loops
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


def alternate_entry(args, qemu):
    # A branch to the low can supply its own value in a0. Deleting the
    # upper and rebasing the ADDI to zero would change 16+26 into 26.
    pattern = """
.globl _start,upper,low
_start:
    li a0,16
    {jump}
upper:
    lui a0,%hi(amount)
    {extra}
low:
    addi a0,a0,%lo(amount)
    li a7,93
    ecall
"""
    for i, (jump, extra) in enumerate([("j low", ""), ("j low", "addi t0,a0,%lo(amount)"),
                                        ("j upper+4", "")]):
        source = pattern.format(jump=jump, extra=extra)
        obj = integer(args, "alternate", source)
        inputs = [obj, "--defsym=amount=26"]
        for flag in ["--relax", "--no-relax"]:
            path = f"alternate-{i}{flag}"
            image, names = reference(args.ref, path, 243, [flag, *inputs])
            require(word(image, names["upper"]) == 0x537, "alternate entry lost the LUI")
            require(word(image, names["low"]) == 0x01a50513, "alternate entry lost a0")
            if qemu:
                execute(qemu, path, 42)
        if i == 0:
            # The old, unsafe layout can be built with a literal JAL +4
            # in place of the reference to low. Reject it for the real input.
            other = integer(args, "literal", pattern.format(jump=".word 0x0040006f", extra=""))
            bad, syms = reference(args.ref, "literal-jump", 243, [other, inputs[1]])
            require(syms["upper"] == syms["low"], "missing negative control")
            Path("stripped-jump").write_bytes(stripped(bad))
            for flag, file in [("--audit", "literal-jump"), ("--audit-stripped", "stripped-jump")]:
                run(args.ref, flag, file, *inputs, failure="uncaught exception")
            if args.bald:
                run(args.bald, "-static", "-o", "alternate.bald", *inputs)
                run(args.ref, "--audit", "alternate.bald", *inputs)
                if qemu:
                    execute(qemu, "alternate.bald", 42)

    # An independent function entry is significant even without an
    # incoming relocation. Ordinary labels on the low are movable.
    obj = integer(args, "alternate", pattern.format(jump="", extra=".type low,@function"))
    _, names = reference(args.ref, "function-low", 243, [obj, "--defsym=amount=26"])
    require(names["upper"]+4 == names["low"], "rebased a function entry")


def stack_frames(args, qemu):
    # The unwind program uses the low instruction's address to mark
    # the end of the prologue after both registers have been saved.
    obj = rv_object(args, "save-frame", """
.text
.weak optional
.globl _start,high,first,low
.type _start,@function
_start:
.cfi_startproc
    addi sp,sp,-16
    .cfi_def_cfa_offset 16
high: lui a5,%hi(optional)
first:
    c.sdsp s0,0(sp)
    c.sdsp ra,8(sp)
low:
    .cfi_offset s0,-16
    .cfi_offset ra,-8
    addi a5,a5,%lo(optional)
    addi a0,a5,42
    addi sp,sp,16
    li a7,93
    ecall
.cfi_endproc
.size _start,.-_start
""", "-march=rv64imac", "-mabi=lp64", "-mrelax")
    for flag in ["--relax", "--no-relax"]:
        inputs = [flag, obj]
        name = "frame-save" + flag
        data, syms = reference(args.ref, name, 243, inputs)
        start, size = functions(data)["_start"]
        length, pos, program = read_frames(data)[start]
        advance = 4 if flag == "--relax" else 8
        require(length == size and syms["low"]-syms["high"] == advance, name)
        require(program[:4] == bytes([0x42, 0x0e, 16, 0x40+advance]), "stale CFA advance")
        damaged = bytearray(data)
        damaged[pos+17+3] ^= 4
        Path("bad-advance").write_bytes(damaged)
        run(args.ref, "--audit", "bad-advance", *inputs, failure="uncaught exception")
        if qemu:
            execute(qemu, name, 42)
        for tool in [args.bald, args.lld, shutil.which("riscv64-linux-gnu-ld")]:
            if tool:
                run(tool, "-static", "-z", "separate-code", "-o", "external", *inputs)
                run(args.ref, "--audit", "external", *inputs)
                if qemu:
                    execute(qemu, "external", 42)


def stack_saves(args, qemu):
    # GCC can schedule the function prologue between the two
    # relocations of the first optional function address.
    for width, store, load in [("w", "sw", "lw"), ("d", "sd", "ld")]:
        for compressed in [False, True]:
            save = "c." + store + "sp" if compressed else store
            arch = "rv64imac" if compressed else "rv64im"
            name = "weak-save-" + width + str(compressed)
            obj = rv_object(args, name, f"""
.weak optional
.globl _start,high,first,low
_start:
    addi sp,sp,-16
    li s0,42
high: lui a5,%hi(optional)
first:
    {save} ra,8(sp)
    {save} s0,0(sp)
low: addi a5,a5,%lo(optional)
    {load} a0,0(sp)
    add a0,a0,a5
    addi sp,sp,16
    li a7,93
    ecall
""", "-march=" + arch, "-mabi=lp64")
            for flag in ["--relax", "--no-relax"]:
                inputs = [flag, obj]
                path = name + flag
                data, syms = reference(args.ref, path, 243, inputs)
                first, low = syms["first"], syms["low"]
                require(first - syms["high"] == (0 if flag == "--relax" else 4), path)
                require(low-first == (4 if compressed else 8), "changed stack stores")
                audit_damage(args.ref, inputs, data, [at(data, first), at(data, low-1), at(data, low)])
                if qemu:
                    execute(qemu, path, 42)
                for tool in [args.bald, args.lld, shutil.which("riscv64-linux-gnu-ld")]:
                    if not tool:
                        continue
                    run(tool, "-static", "-z", "separate-code", "-o", "external", *inputs)
                    run(args.ref, "--audit", "external", *inputs)
                    Path("save-bare").write_bytes(stripped(Path("external").read_bytes()))
                    run(args.ref, "--audit-stripped", "save-bare", *inputs)
                    if qemu:
                        execute(qemu, "external", 42)

    # The stripped image has no symbol for the writable contribution.
    # Discover it from the real gp load after the compressed save.
    obj = rv_object(args, "gp-save", """
.globl _start,high,low,second,item
_start:
.option push
.option norelax
    lla gp,__global_pointer$
.option pop
    addi sp,sp,-16
high: lui t1,%hi(item)
    c.sdsp ra,8(sp)
low: lw t0,%lo(item)(t1)
    c.sdsp s0,0(sp)
second: lw t1,%lo(item)(t1)
    add a0,t0,t1
    addi sp,sp,16
    li a7,93
    ecall
.data
item: .word 21
""", "-march=rv64imac", "-mabi=lp64")
    inputs = ["--relax-gp", "--defsym=__global_pointer$=0x402020", obj]
    data, syms = reference(args.ref, "gp-save", 243, inputs)
    require(syms["low"] == syms["high"]+2 and syms["second"] == syms["low"]+6,
            "unexpected stack save widths")
    for label in ["low", "second"]:
        require(word(data, syms[label]) >> 15 & 31 == 3, "missing gp load after compressed save")
    Path("gp-save-bare").write_bytes(stripped(data))
    run(args.ref, "--audit-stripped", "gp-save-bare", *inputs)
    if qemu:
        execute(qemu, "gp-save", 42)

    for i, (rd, gap, extra) in enumerate([
        ("a5", "sd a5,8(sp)", ""),
        ("a5", "c.sdsp a5,8(sp)", ""),
        ("a5", "sd ra,8(a5)", ""),
        ("sp", "sd ra,8(sp)", ""),
        ("a5", "sd ra,8(sp)", ".type first,@function"),
        ("a5", "c.sdsp ra,8(sp)", ".data\n.quad first"),
        ("a5", "c.sdsp ra,8(sp)", """.data
.reloc ., R_RISCV_SET8, first
.reloc ., R_RISCV_SUB8, _start
.byte 0"""),
        ("a5", "sd ra,8(sp)\naddi a5,a5,1", ""),
    ]):
        name = f"unsafe-save-{i}"
        obj = rv_object(args, name, f"""
.weak optional
.globl _start,first
_start: lui {rd},%hi(optional)
first:  {gap}
    addi {rd},{rd},%lo(optional)
    ret
{extra}
""", "-march=rv64imac", "-mabi=lp64")
        _, syms = reference(args.ref, name, 243, [obj])
        require(syms["first"] == syms["_start"] + 4, "removed a necessary high instruction")


def bases(args):
    qemu = shutil.which("qemu-riscv64")
    limits(args, qemu)
    multi(args, qemu)
    alternate_entry(args, qemu)
    stack_saves(args, qemu)
    stack_frames(args, qemu)
    arithmetic(args)
    loops(args)
    print("RISC-V x0 and gp relaxation, signed limits and multiple low users passed")
