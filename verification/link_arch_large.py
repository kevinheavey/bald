"""Long, contiguous code sections with fixed-width transfers on either side."""

from pathlib import Path
import struct

from link_arch_audit import stripped
from link_arch_islands import via
from link_arch_leading import destination, script
from link_arch_matrix import tool
from link_arch_riscv import jal_delta
from link_arch_rv_range import target as rv_target
from link_arch_tools import assemble, execute, word
from link_arch_veneers import target
from link_reference_tools import at, require, run, symbols


def image(args, arch, mode, *files):
    path = f"{arch}{mode}-{Path(files[-1]).stem}"
    inputs = ["--extend-branches", "--gc-sections", mode, *files]
    run(args.ref, "-o", path, *inputs, timeout=240)
    raw = Path(path).read_bytes()
    execute("qemu-" + arch, path, 42)
    Path("bare").write_bytes(stripped(raw))
    for opt, name in [("--check", path), ("--audit", path), ("--audit-stripped", "bare")]:
        run(args.ref, opt, name, *inputs, timeout=240)
    return raw, {key: entry[0] for key, entry in symbols(path).items()}


def arm(args):
    obj = assemble(args.clang, "aarch64", "middle", """
.text
.p2align 6
.space 1048576
.globl _start,zero,nonzero,unequal,equal,clear,setbit
.type _start,%function
_start:
    mov x0,#42
    mov x1,#0
    cmp x0,#42
    adr x15,1f
zero:     cbz x0,finish
nonzero:  cbnz x1,finish
unequal:  b.ne finish
clear:    tbz x0,#1,finish
setbit:   tbnz x0,#56,finish
    b.ne 1f
    adr x12,1f
    cmp x12,x15
    b.ne 1f
    add x0,x0,#1
    cmp x0,#43
    sub x0,x0,#1
equal:    b.eq finish
1:  brk #0
.size _start,.-_start
.space 1048576
""")
    # The first five tests must return with the register and flag
    # state intact. Only the final equality test should take its branch.
    dest = destination(args)
    tests = [("zero", 19, 0xb4000000), ("nonzero", 19, 0xb5000001),
             ("unequal", 19, 0x54000001), ("equal", 19, 0x54000000),
             ("clear", 14, 0x36080000), ("setbit", 14, 0xb7c00000)]
    for addr, mode in [(0x10000000, "--no-relax"), (0x800000, "--relax")]:
        script(addr)
        raw, names = image(args, "aarch64", mode, "-T", "leading.ld", obj, dest)
        for key, bits, op in tests:
            pc = names[key]
            test = target(raw, pc)
            body = via(raw, test, bits)
            require(pc-test > 1048576 and word(raw, pc) >> 26 == 5, (key, "dispatch"))
            require(word(raw, test) & ~(((1<<bits)-1)<<5) == op, (key, "test"))
            require(word(raw, test+4) >> 26 == 5 and target(raw, test+4) == pc+4, (key, "return"))
            if addr == 0x10000000:
                load = struct.unpack_from("<IIQ", raw, at(raw, body))
                require(load == (0x58000050, 0xd61f0200, addr), (key, "literal"))
            else:
                require(target(raw, body) == addr, (key, "jump"))
    print("AArch64 tests beyond both 19-bit branch ranges passed", flush=True)


def riscv(args):
    obj = assemble(args.clang, "riscv64", "long", """
.text
.globl _start,forward,after,nearby,other,back
.type nearby,@function
.type other,@function
_start:
    li a0,40
forward:
    .reloc ., R_RISCV_JAL,other
    .word 0xef
after:
    li a7,93
    ecall
nearby:
    addi a0,a0,1
    ret
    .fill 262144,4,0x13
other:
    addi a0,a0,1
back:
    .reloc ., R_RISCV_JAL,nearby
    .word 0x6f
""", "-march=rv64i", "-mabi=lp64")
    for mode in ["--no-relax", "--relax"]:
        raw, names = image(args, "riscv64", mode, obj)
        require(names["after"] == names["forward"]+8, "shifted return address")
        require(rv_target(raw, names["forward"], 1, 1, 8) == names["other"], "forward call")
        require(rv_target(raw, names["back"], 6, 0, 8) == names["nearby"], "backward tail")
    print("RV64 call and tail jump across a 1 MiB section interior passed", flush=True)

    # Neither destination is a function entry. Clobbering t1 on
    # either trip would change the exit status. A fixed jump across
    # the first proposed cut forces a different forward relay.
    obj = assemble(args.clang, "riscv64", "inside", """
.text
.globl _start,forward,landing,fixed,resume,other,back
_start:
    addi t1,x0,41
forward:
    .reloc ., R_RISCV_JAL,other
    .word 0x6f
landing:
    addi a0,t1,0
    li a7,93
    ecall
    .fill (1044476-20)/4,4,0x13
fixed:
    .word 0x0080006f
    .word 0x13
resume:
    .fill 1034,4,0x13
other:
    addi t1,t1,1
back:
    .reloc ., R_RISCV_JAL,landing
    .word 0x6f
""", "-march=rv64i", "-mabi=lp64")
    raw, names = image(args, "riscv64", "--relax", obj)

    def jump(pc):
        inst = word(raw, pc)
        require(inst & 4095 == 0x6f, "relay clobbers a register")
        return pc + jal_delta(inst)

    require(jump(names["fixed"]) == names["resume"], "fixed displacement changed")
    for src, dest in [("forward", "other"), ("back", "landing")]:
        hop = jump(names[src])
        require(jump(hop) == names[dest] and jump(hop-4) == hop+4, "interior JAL relay")
    print("RV64 register-preserving interior relays in both directions passed", flush=True)


def branches(args):
    for arch, check in [("aarch64", arm), ("riscv64", riscv)]:
        if not args.arch or args.arch == arch:
            tool("qemu-" + arch)
            check(args)
