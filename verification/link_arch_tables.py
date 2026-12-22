"""Call through signed PC-relative tables and recover them without symbols."""

from pathlib import Path
import shutil
import struct

from link_arch_audit import audit_damage, stripped
from link_arch_tools import assemble, damage, execute, reference, reject, signed, word
from link_reference_tools import at, require, run, symbols, symbol_table_header


def table(args, target, entries):
    # Older integrated assemblers do not know the spelling of GOT32_PCREL.
    # Let them produce symbols and RELA addends, then set the relocation tags.
    kind = "R_AARCH64_PREL32" if target == "aarch64" else "R_RISCV_32_PCREL"
    records = "".join(f".reloc ., {kind}, {expr}\n.word 0\n" for _, expr in entries)
    obj = assemble(args.clang, target, "table", f"""
.section .rodata.table,"a",%progbits
.p2align 2
.globl table,answer
.type answer,%function
.weak absent
.type absent,%function
table:
{records}
""")
    data = bytearray(Path(obj).read_bytes())
    _, rows = symbol_table_header(data)
    [rela] = [p for p in rows if struct.unpack_from("<I", data, p+4)[0] == 4]
    off, size = struct.unpack_from("<QQ", data, rela+24)
    require(size == len(entries)*24, "table relocation count")
    for i, (code, _) in enumerate(entries):
        struct.pack_into("<I", data, off+24*i+8, code)
    Path(obj).write_bytes(data)
    return obj


def inspect(args, path, inputs, arm, weak=False, *, place_weak=False):
    run(args.ref, "--audit", path, *inputs)
    data = Path(path).read_bytes()
    Path("stripped").write_bytes(stripped(data))
    run(args.ref, "--audit-stripped", "stripped", *inputs)
    names = symbols(path)
    base, answer = names["table"][0], names["answer"][0]

    def pointer(i):
        pc = base+4*i
        return pc + signed(word(data, pc), 32)

    require([pointer(i) - answer for i in range(3)] == [0, 1, -1], "PLT32 addends")
    changed = [base, base+4, base+8]
    slot = pointer(3)-4
    other = pointer(6)
    require(slot % 8 == 0 and pointer(4)+4 == pointer(5) == slot, "PC-relative GOT addends")
    require(abs(other-slot) == 8, "one slot per key")
    for addr, value in [(slot, answer), (other, 0)]:
        require(struct.unpack_from("<Q", data, at(data, addr))[0] == value, "slot contents")
    changed += [base+12, base+16, base+20, base+24, slot, other]
    if weak:
        for i, addend in enumerate([7, -7, 0], 7):
            expected = base+4*i if arm or place_weak else 0
            require(pointer(i) == expected+addend, ("weak PLT32", path, i, pointer(i), expected+addend))
            changed.append(base+4*i)
        if not arm:
            require(pointer(10) == 7, "ordinary weak 32_PCREL must still use zero")
            # Copy the LLD weak PLT convention to a resolved PLT word
            # or a plain 32_PCREL field. Neither substitution is valid.
            for index, value in [(1, 1), (10, 7)]:
                bad = bytearray(data)
                struct.pack_into("<I", bad, at(data, base+4*index), value)
                for flag, image in [("--audit", bad), ("--audit-stripped", stripped(bad))]:
                    Path("bad-weak-table").write_bytes(image)
                    run(args.ref, flag, "bad-weak-table", *inputs, failure="uncaught exception")
    audit_damage(args.ref, inputs, data, [at(data, a) for a in changed])
    return changed


def zero_base_weak(args, path, inputs):
    # Check the GNU encoding even without Bald. It is valid in both
    # audits but differs from the producer's place-relative word.
    data = bytearray(Path(path).read_bytes())
    base = symbols(path)["table"][0]
    offsets = []
    for i, addend in enumerate([7, -7, 0], 7):
        pc = base+4*i
        offsets.append(at(data, pc))
        struct.pack_into("<i", data, offsets[-1], addend-pc)
    Path("legacy").write_bytes(data)
    run(args.ref, "--check", "legacy", *inputs, failure="does not satisfy")
    run(args.ref, "--audit", "legacy", *inputs)
    Path("legacy-bare").write_bytes(stripped(data))
    run(args.ref, "--audit-stripped", "legacy-bare", *inputs)
    audit_damage(args.ref, inputs, data, offsets)


def high_weak(args):
    # A reader can test a zero displacement at any load address.
    start = assemble(args.clang, "riscv64", "high", """
.globl _start,answer
_start:
answer:
    lla t0,table
    lw t1,0(t0)
    bnez t1,.Lbad
    lw t1,4(t0)
    addi a0,t1,34
    li a7,93
    ecall
.Lbad:
    ebreak
""")
    Path("high.ld").write_text("""
SECTIONS {
    .text 0x100000000 : { *(.text) }
    .rodata 0x100001000 : { *(.rodata.table) }
}
""")
    addends = [0, 8, -7, -(1 << 31), (1 << 31)-1]
    obj = table(args, "riscv64", [(59, f"absent{n:+d}") for n in addends])
    inputs = ["-T", "high.ld", start, obj]
    data, names = reference(args.ref, "weak-high", 243, inputs)
    base = names["table"]
    require(base == 0x100001000, "misplaced high table")
    for name, tool in [("weak-high", args.ref), ("high.bald", args.bald), ("high.lld", args.lld)]:
        if not tool:
            continue
        if tool != args.ref:
            mode = ["--flavor", "ld.lld"] if tool == args.bald else []
            run(tool, *mode, "-static", "-o", name, *inputs)
            run(args.ref, "--audit", name, *inputs)
        image = Path(name).read_bytes()
        require([signed(word(image, base+4*i), 32) for i in range(len(addends))] == addends,
                (name, "high weak PLT32 addends"))
        Path("high-bare").write_bytes(stripped(image))
        run(args.ref, "--audit-stripped", "high-bare", *inputs)
        if qemu := shutil.which("qemu-riscv64"):
            execute(qemu, name, 42)
    # Truncation of an out-of-range legacy displacement is never valid.
    bad = bytearray(data)
    struct.pack_into("<I", bad, at(data, base), -base % (1 << 32))
    for flag, image in [("--audit", bad), ("--audit-stripped", stripped(bad))]:
        Path("wrapped").write_bytes(image)
        run(args.ref, flag, "wrapped", *inputs, failure="uncaught exception")
    for kind, expr in [(57, "absent"), (59, "absent+2147483648"), (59, "absent-2147483649")]:
        table(args, "riscv64", [(kind, expr)])
        reject(args.ref, "signed PC-relative word out of range", *inputs)


def tables(args):
    for target, machine, plt, body, answer in [
        ("aarch64", 183, 314, """
    adrp x9,table
    add x9,x9,:lo12:table
    ldrsw x10,[x9]
    add x10,x9,x10
    blr x10
    mov w11,w0
    ldrsw x10,[x9,#12]
    add x10,x9,x10
    ldr x10,[x10,#8]
    blr x10
    add w0,w11,w0
    mov x8,#93
    svc #0
""", "mov w0,#21"),
        ("riscv64", 243, 59, """
.L1: auipc s0,%pcrel_hi(table)
    addi s0,s0,%pcrel_lo(.L1)
    lw t1,0(s0)
    add t1,t1,s0
    jalr t1
    mv s1,a0
    lw t1,12(s0)
    add t1,t1,s0
    ld t1,8(t1)
    jalr t1
    add a0,s1,a0
    li a7,93
    ecall
""", """
    .option rvc
    .option relax
    c.nop
    tail inner
.globl inner
inner: li a0,21
"""),
    ]:
        qemu = shutil.which("qemu-" + target)
        start = assemble(args.clang, target, "indirect", ".globl _start\n_start:\n" + body)
        fn = assemble(args.clang, target, "function", f"""
.globl answer
.type answer,%function
answer: {answer}
    ret
""")
        rows = [(plt, "answer"), (plt, "answer+1"), (plt, "answer-1")]
        arm = machine == 183
        got = 315 if arm else 41
        indirect = [(got, expr) for expr in ["answer+4", "answer-4", "answer", "absent"]]
        inputs = ["--gc-sections", start, table(args, target, rows+indirect), fn]
        program = "indirect-" + target
        data, names = reference(args.ref, program, machine, inputs)
        if not arm:
            # The slot+4 addend does not point into answer's tail call.
            require(names["inner"] - names["answer"] == 4, "GOT addend pinned a code edit")
        changed = inspect(args, program, inputs, arm)
        damage(args.ref, inputs, data, *changed)
        if qemu:
            execute(qemu, program, 42)
        for tool in [args.bald, args.lld]:
            if tool:
                run(tool, "-static", "-o", "other", *inputs)
                inspect(args, "other", inputs, arm)
                if qemu:
                    execute(qemu, "other", 42)

        # On RV64, Bald's GNU mode uses zero and its LLD mode uses P.
        # AArch64 uses P in both modes.
        weak = [(plt, "absent"+offset) for offset in ["+7", "-7", ""]]
        if not arm:
            weak.append((57, "absent+7"))
        table(args, target, rows+indirect+weak)
        reference(args.ref, program+"-weak", machine, inputs)
        inspect(args, program+"-weak", inputs, arm, True, place_weak=True)
        if not arm:
            zero_base_weak(args, program+"-weak", inputs)
        if args.bald:
            for flavor in ["ld.bfd", "ld.lld"]:
                path = "weak.bald." + flavor
                run(args.bald, "--flavor", flavor, "-static", "-z", "separate-code", "-o", path, *inputs)
                inspect(args, path, inputs, arm, True, place_weak=flavor == "ld.lld")
        if args.lld:
            run(args.lld, "-static", "-o", "weak.lld", *inputs)
            inspect(args, "weak.lld", inputs, arm, True, place_weak=True)

        base = names["table"] - names["answer"]
        for delta in [-(1 << 31), (1 << 31)-1, -(1 << 31)-1, 1 << 31]:
            table(args, target, [(plt, f"answer{base+delta:+d}")]+rows[1:]+indirect)
            if -(1 << 31) <= delta < 1 << 31:
                edge, sym = reference(args.ref, program+str(delta), machine, inputs)
                require(signed(word(edge, sym["table"]), 32) == delta, "PLT32 signed boundary")
            else:
                reject(args.ref, "signed PC-relative word out of range", *inputs)
        p = names["table"] + 12
        slot = p + signed(word(data, p), 32) - 4
        for delta in [-(1 << 31), (1 << 31)-1, -(1 << 31)-1, 1 << 31]:
            table(args, target, rows + [(got, f"answer{p-slot+delta:+d}")] + indirect[1:])
            if -(1 << 31) <= delta < 1 << 31:
                edge, sym = reference(args.ref, program+"-slot"+str(delta), machine, inputs)
                require(signed(word(edge, sym["table"]+12), 32) == delta, "signed GOT edge")
            else:
                reject(args.ref, "signed PC-relative word out of range", *inputs)
    high_weak(args)
    print("Static PLT32, GOTPCREL32 and GOT32_PCREL tables, signed edges and weak functions passed")
