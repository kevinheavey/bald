"""Independent RV64 layout enumeration, coupled edits and GOT subsets."""

from itertools import product
from pathlib import Path
import shutil

from link_arch_audit import audit_damage, stripped
from link_arch_got import got_section, got_target
from link_arch_optimize import reversed_groups
from link_arch_pairs import section_names
from link_arch_riscv import b_delta, rv_object
from link_arch_rvgot import PAIRS
from link_arch_tools import execute, reference, word
from link_reference_tools import at, require, run


def run_layout(args, name, addr, obj, *other):
    Path("exact.ld").write_text(f"""
SECTIONS {{
    . = {addr};
    .text : {{ *(.text) }}
    . = {addr + 8192};
    .got : {{ *(.got) }}
}}
""")
    inputs = ["-T", "exact.ld", obj, *other]
    image, labels = reference(args.ref, name, 243, inputs)
    Path("exact-stripped").write_bytes(stripped(image))
    run(args.ref, "--audit-stripped", "exact-stripped", *inputs)
    if qemu := shutil.which("qemu-riscv64"):
        execute(qemu, name, 42)
    return inputs, image, labels


def shared_slots(args, one=64, two=68, *, sweep=False):
    # From this high address an eight-byte pair must use a slot.
    # The first and last loads share one. The two branches limit the
    # range of offsets at which the label after the third load can land.
    high = 0x90000000
    obj = rv_object(args, "cost", PAIRS + f"""
.p2align 3
.option relax
.globl _start,j0,p1,j1,p2,stop,one,two,upper,lower
_start: pair 10,one
j0: tail p1
    .reloc ., R_RISCV_ALIGN, 6
    .2byte 1,1,1
p1: pair 11,two
j1: tail p2
p2: pair 12,one
stop:
    .reloc ., R_RISCV_BRANCH, upper
    .word 0x1063
    .reloc ., R_RISCV_BRANCH, lower
    .word 0x1063
    add a0,a0,a1
    add a0,a0,a2
    addi a0,a0,{42-2*one-two}
    li a7,93
    ecall
""")

    def widths(value):
        # An eliminated AUIPC leaves C.LI or ADDI. A retained load
        # occupies two words and requires an eight-byte GOT slot.
        return (2, 4, 8) if -32 <= value < 32 else (4, 8)

    tails = (2, 4, 8)
    layouts = set()
    for a, j, b, k, c in product(widths(one), tails, widths(two), tails, widths(one)):
        start = (a+j+7)//8*8
        stop = start+b+k+c
        table = 8*int(a == 8 or c == 8) + 8*int(b == 8)
        layouts.add((stop+table, stop, a, start, start+b, start+b+k))
    intervals = [(22, 30)]
    if sweep:
        intervals = [(lo, lo+n) for lo in range(14, 42, 2) for n in (0, 4, 12)]
    inputs = [obj, reversed_groups(obj)]
    checks = 0
    for lo, hi in intervals:
        valid = {x for x in layouts if lo <= x[1] <= hi}
        if sweep and not valid:
            continue
        best = min(valid)
        if not sweep:
            # Minimizing code alone would choose 22 + 8 over 24 + 0.
            require(min(x[1] for x in valid) == 22 and best[:2] == (24, 24), "cost fixture")
        previous = None
        for i, file in enumerate(inputs):
            name = f"cost-{one}-{two}-{lo}-{hi}-{i}"
            _, data, labels = run_layout(args, name, high, file,
                                         f"--defsym=upper={high+lo+4094}",
                                         f"--defsym=lower={high+hi+4-4096}",
                                         f"--defsym=one={one}", f"--defsym=two={two}")
            points = [labels[k]-high for k in ["stop", "j0", "p1", "j1", "p2"]]
            size = got_section(data)[1] if b".got" in section_names(data) else 0
            actual = (points[0]+size, *points)
            context = (one, two, lo, hi, actual, best)
            if sweep:
                require(actual in valid and actual[0] == best[0], context)
            else:
                require(actual == best, context)
            require(previous is None or previous == actual, ("RELA order", context))
            previous = actual
            checks += 1
    return checks


def global_choices(args):
    shared_slots(args)
    base = 0x401000
    # Neither of the first two changes alone preserves the pinned NOP.
    # The last change alone works but prevents shortening both earlier
    # calls. All three together overflow the fixed forward branch.
    obj = rv_object(args, "together", """
.p2align 3
.globl a,b,c,stop,pin,_start,upper
    .2byte 1
a:  call stop
b:  call stop
    .reloc ., R_RISCV_ALIGN, 6
    .2byte 1
pin:
    .2byte 1,1
c:  call stop
stop:
    .reloc ., R_RISCV_BRANCH, upper
    .word 0x63
_start:
    li a0,42
    li a7,93
    ecall
""")
    for i, file in enumerate([obj, reversed_groups(obj)]):
        inputs, image, labels = run_layout(args, f"together-{i}", base, file,
                                            f"--defsym=upper={base+32+4094-8}")
        require([labels[k]-base for k in ["a", "b", "pin", "c", "stop"]] ==
                [2, 6, 12, 16, 24], "missed coupled edits across ALIGN")
        require(b_delta(word(image, labels["stop"])) == 4094, "wrong forward bound")
        audit_damage(args.ref, inputs, image, [at(image, labels[k]) for k in ["a", "pin", "c"]])

    # Each tail can occupy two, four or eight bytes. Two fixed branch
    # displacements define an interval of feasible total savings. For
    # narrow intervals neither endpoint of the search is a valid link.
    tails = rv_object(args, "interval", """
.globl t0_,t1_,t2_,t3_,upper,lower,stop,_start
t0_: tail stop
t1_: tail stop
t2_: tail stop
t3_: tail stop
stop:
    .reloc ., R_RISCV_BRANCH, upper
    .word 0x63
    .reloc ., R_RISCV_BRANCH, lower
    .word 0x63
_start:
    li a0,42
    li a7,93
    ecall
""")
    for low, high in [(0, 1), (4, 4), (8, 10), (12, 15), (16, 16), (19, 21), (22, 24)]:
        valid = [w for w in product((2, 4, 8), repeat=4) if low <= 32-sum(w) <= high]
        for i, file in enumerate([tails, reversed_groups(tails)]):
            inputs, image, labels = run_layout(
                args, f"interval-{low}-{i}", base, file,
                f"--defsym=upper={base+32+4094-(high & ~1)}",
                f"--defsym=lower={base+36-4096-((low+1) & ~1)}")
            points = [labels[f"t{n}_"] for n in range(4)] + [labels["stop"]]
            sizes = tuple(b-a for a, b in zip(points, points[1:]))
            require(sizes in valid and sum(sizes) == min(map(sum, valid)), (sizes, low, high))
            if i == 0:
                first = sizes
            else:
                require(sizes == first, "RELA order changed the selected plan")

    # At this high PC a direct pair cannot reach either absolute symbol
    # with AUIPC. Each direct load must also shrink. The branch permits
    # one such edit, so one of the two GOT slots must remain.
    high = 0x90000000
    loads = rv_object(args, "subset", PAIRS + """
.globl _start,second,stop,upper,one,two
_start: pair 10,one
second: pair 11,two
stop:
    .reloc ., R_RISCV_BRANCH, upper
    .word 0x1063
    add a0,a0,a1
    li a7,93
    ecall
""")
    for i, file in enumerate([loads, reversed_groups(loads)]):
        inputs, image, labels = run_layout(args, f"subset-{i}", high, file,
                                            f"--defsym=upper={high+16+4094-6}",
                                            "--defsym=one=19", "--defsym=two=23")
        slot, size = got_section(image)
        require(labels["second"] == high+2 and labels["stop"] == high+10 and size == 8 and
                got_target(image, 243, high+2) == slot, "missed minimum direct-load subset")
        audit_damage(args.ref, inputs, image, [at(image, p) for p in [high, high+2, slot]])
    # All loads use the same live, non-absolute address. They must
    # never cause a traversal of all combinations of indirect loads.
    obj = rv_object(args, "many-loads", PAIRS + """
.globl _start,stop,target
_start:
    .rept 24
    pair 10,target
    .endr
stop:
    lw a0,0(a0)
    li a7,93
    ecall
.data
target: .word 42
""")
    image, labels = reference(args.ref, "many-loads", 243, [obj])
    require(labels["stop"] == labels["_start"] + 24*8 and b".got" not in section_names(image),
            "unexpected GOT or width for automatic addresses")
    for off in range(0, 24*8, 8):
        require(word(image, labels["_start"] + off + 4) & 0xfffff == 0x50513, "expected ADDI")
    if qemu := shutil.which("qemu-riscv64"):
        execute(qemu, "many-loads", 42)
    # A fixed-width GOT bound alone cannot prune this search. Each
    # direct load can lose its AUIPC, its low word can become C.LI,
    # and the guarded CALL can become JAL without losing its link.
    body = "".join(f"""
.weak optional{i}
    pair 10,optional{i}
    .reloc ., R_RISCV_RVC_BRANCH, 1f
    .2byte 0xc101
    call optional{i}
1:
""" for i in range(12))
    obj = rv_object(args, "many-guards", PAIRS + """
.option rvc
.option relax
.globl _start,stop
_start:
""" + body + """
stop:
    li a0,42
    li a7,93
    ecall
""", "-march=rv64imac", "-mabi=lp64")
    image, labels = reference(args.ref, "many-guards", 243, [obj])
    require(labels["stop"] == labels["_start"] + 12*8 and b".got" not in section_names(image),
            "missed simultaneous GOT, low instruction or call savings")
    for pc in range(labels["_start"], labels["stop"], 8):
        require(word(image, pc) & 0xffff == 0x4501 and word(image, pc+4) == 0xef,
                "guard lost the zero address or the call link")
    Path("guards-stripped").write_bytes(stripped(image))
    run(args.ref, "--audit-stripped", "guards-stripped", obj)
    if qemu:
        execute(qemu, "many-guards", 42)
    print("RV64 simultaneous width changes, exhaustive boundary search and GOT subsets passed")
