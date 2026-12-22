"""Check hinted RV64 address loads in direct, immediate and indirect forms."""

from pathlib import Path
import shutil
import struct

from link_arch_audit import audit_damage, stripped
from link_arch_got import got_section, got_target
from link_arch_pairs import section_names
from link_arch_riscv import half, rv_object
from link_arch_tables import table
from link_arch_tools import execute, reference, signed, word
from link_reference_tools import at, require, run


# Some assemblers omit the upper hint. Spell out AUIPC and LD so each
# object has the same relocation groups, with or without the C extension.
PAIRS = r"""
.option norelax
.macro pair rd,target
.Lhi\@:
    .reloc ., R_RISCV_GOT_HI20, \target
    .reloc ., R_RISCV_RELAX, 0
    .word 0x17+128*\rd
    .reloc ., R_RISCV_PCREL_LO12_I, .Lhi\@
    .reloc ., R_RISCV_RELAX, 0
    .word 0x3003+32896*\rd
.endm
"""


def rv_got_pairs(args):
    qemu = shutil.which("qemu-riscv64")

    def check(name, inputs, tools=()):
        raw, labels = reference(args.ref, name, 243, inputs)
        for tool in [None, *filter(None, tools)]:
            path = name
            if tool:
                path += ".external"
                run(tool, "-static", "-o", path, *inputs)
                run(args.ref, "--audit", path, *inputs)
            Path("bare").write_bytes(stripped(Path(path).read_bytes()))
            run(args.ref, "--audit-stripped", "bare", *inputs)
            if qemu:
                execute(qemu, path, 42)
        return raw, labels

    source = PAIRS + """
.globl _start,next,weakptr,body,done,value,one,two
.weak missing
_start: pair 10,one
next: pair 11,two
weakptr: pair 12,missing
body: pair 13,value
done:
    lw a3,0(a3)
    add a0,a0,a1
    add a0,a0,a2
    add a0,a0,a3
    li a7,93
    ecall
.data
value: .word 43
"""
    for compressed in [True, False]:
        flags = [] if compressed else ["-march=rv64i", "-mabi=lp64"]
        obj = rv_object(args, "address-load", source, *flags)
        for limit, relax in [(31, True), (32, True), (2047, True), (2048, True), (31, False)]:
            inputs = ["--relax" if relax else "--no-relax", obj,
                      f"--defsym=one={limit}", f"--defsym=two={hex(2**64-1-limit)}"]
            name = f"direct-{compressed}-{limit}-{relax}"
            raw, labels = check(name, inputs, [args.bald, args.lld])
            points = [labels[k] for k in ["_start", "next", "weakptr", "body", "done"]]
            changed = [at(raw, pc) for pc in points[:-1]]
            for i, value in enumerate([limit, -limit-1, 0]):
                pc = points[i]
                if not relax or value < -2048 or value > 2047:
                    slot = got_target(raw, 243, pc)
                    require(points[i+1]-pc == 8 and struct.unpack_from("<q", raw, at(raw, slot))[0]
                            == value, "indirect GOT load")
                    changed.append(at(raw, slot))
                elif compressed and -32 <= value < 32:
                    w = half(raw, pc)
                    imm = signed((w >> 12 & 1) * 32 + (w >> 2 & 31), 6)
                    require(points[i+1]-pc == 2 and w & 0xef83 == 0x4001 + (10+i)*128
                            and imm == value, "C.LI address")
                else:
                    require(points[i+1]-pc == 4 and word(raw, pc) ==
                            ((value & 4095) << 20) + (10+i)*128 + 0x13, "ADDI x0 address")
            pc = points[3]
            if relax:
                hi, lo = word(raw, pc), word(raw, pc+4)
                require(hi & 4095 == 0x697 and lo & 0xfffff == 0x68693 and pc +
                        signed(hi & 0xfffff000, 32) + signed(lo >> 20, 12) == labels["value"],
                        "direct AUIPC/ADDI address")
                changed.append(at(raw, pc+4))
                if limit <= 2047:
                    require(b".got" not in section_names(raw), "unused GOT")
                else:
                    require(got_section(raw)[1] == 16, "slots at signed 12-bit boundary")
            else:
                require(got_section(raw)[1] == 32, "unrelaxed slots")
            if compressed and limit in [31, 32, 2048]:
                audit_damage(args.ref, inputs, raw, changed)

    # A new alignment can shift the direct pair independently of other
    # optional edits. An unreachable data symbol keeps its slot without
    # disabling immediate loads of unrelated absolute symbols.
    aligned = source.replace("_start:", """
.p2align 4
.reloc ., R_RISCV_ALIGN, 14
.2byte 1
.word 0x13,0x13,0x13
_start:""")
    obj = rv_object(args, "aligned-got", aligned)
    for far in [False, True]:
        addr = 0x90000000 if far else 0x410000
        Path("load.ld").write_text(f"""
SECTIONS {{
    . = 0x401000;
    .text : {{ *(.text) }}
    . = 0x402000;
    .got : {{ *(.got) }}
    . = {addr};
    .data : {{ *(.data) }}
}}
""")
        inputs = ["-T", "load.ld", obj, "--defsym=one=31", "--defsym=two=0xffffffffffffffe0"]
        raw, labels = check(f"aligned-got-{far}", inputs)
        require(labels["_start"] == 0x401000 and labels["body"] == 0x401006 and
                labels["value"] == addr, "alignment or independent shortening")
        if far:
            require(got_section(raw) == (0x402000, 8) and
                    got_target(raw, 243, labels["body"]) == 0x402000, "distant symbol fallback")
        else:
            require(word(raw, labels["body"]+4) & 0xfffff == 0x68693, "aligned direct pair")

    # Both keys have many independent users. The far address needs
    # exactly one slot. Every near user can still bypass the table.
    batch = rv_object(args, "many-got", PAIRS + """
.globl _start, nearby, last, far, close
_start:
    .rept 16
    pair 11,far
    .endr
nearby:
    .rept 16
    pair 10,close
    .endr
last:
    lw a0,0(a0)
    li a7,93
    ecall
.data
close: .word 42
.section .high,"aw",@progbits
far: .word 7
""")
    Path("batch.ld").write_text("""
SECTIONS {
    .text 0x401000 : { *(.text) }
    .got 0x402000 : { *(.got) }
    .data 0x410000 : { *(.data) }
    .high 0x90000000 : { *(.high) }
}
""")
    dead = rv_object(args, "dead", ".data\n.globl unused\nunused: .quad 7")
    for gc in [False, True]:
        inputs = (["--gc-sections"] if gc else []) + ["-T", "batch.ld", batch, dead]
        raw, labels = check(f"many-got-{gc}", inputs)
        require(("unused" in labels) != gc, "unused contribution survived section GC")
        slot, size = got_section(raw)
        require(size == 8 and struct.unpack_from("<Q", raw, at(raw, slot))[0] == labels["far"],
                "missing or duplicate far slot")
        require(labels["nearby"] == labels["_start"]+16*8 and labels["last"] == labels["nearby"]+16*8,
                "unexpected GOT pair widths")
        for i in range(16):
            require(got_target(raw, 243, labels["_start"]+i*8) == slot and
                    word(raw, labels["nearby"]+i*8+4) & 0xfffff == 0x50513, "mixed GOT pairs")

    # An unhinted use or a GOT32_PCREL table keeps exactly one slot
    # for the same symbol while the first pair uses the symbol directly.
    for via_table in [False, True]:
        second = """
    lla t1,table
    lw t2,0(t1)
    add t1,t1,t2
    ld t1,0(t1)
""" if via_table else """
.Lslot: auipc t1,%got_pcrel_hi(answer)
    ld t1,%pcrel_lo(.Lslot)(t1)
"""
        obj = rv_object(args, "mixed-got", PAIRS + f"""
.globl _start,second,answer
_start: pair 5,answer
second:
{second}
    lw a0,0(t0)
    lw a1,0(t1)
    add a0,a0,a1
    li a7,93
    ecall
.data
answer: .word 21
""")
        inputs = [obj]
        if via_table:
            inputs.append(table(args, "riscv64", [(41, "answer")]))
        raw, labels = check(f"mixed-got-{via_table}", inputs)
        slot, size = got_section(raw)
        require(size == 8 and struct.unpack_from("<Q", raw, at(raw, slot))[0] == labels["answer"],
                "shared GOT slot")
        require(word(raw, labels["_start"]+4) & 0xfffff == 0x28293, "missed direct load")
        if via_table:
            pc = labels["table"]
            require(pc + signed(word(raw, pc), 32) == slot, "lost table user")
        else:
            require(got_target(raw, 243, labels["second"]) == slot, "lost unhinted user")
        audit_damage(args.ref, inputs, raw, [at(raw, slot), at(raw, labels["_start"]+4)])

    for i, (upper, label, lower, extra) in enumerate([
            (False, "", True, ""),
            (True, "", False, ""),
            (True, ".type low,@function\nlow:", True, ""),
            (True, "", True, ".reloc ., R_RISCV_PCREL_LO12_I, .Lhi\n.word 0x2b383")]):
        hint = ".reloc ., R_RISCV_RELAX, 0"
        obj = rv_object(args, "keep", f"""
.option norelax
.globl _start,value
_start:
.Lhi:
    .reloc ., R_RISCV_GOT_HI20, value
    {hint if upper else ""}
    .word 0x297
{label}
    .reloc ., R_RISCV_PCREL_LO12_I, .Lhi
    {hint if lower else ""}
    .word 0x2b283
    lw a0,0(t0)
    li a7,93
    ecall
    {extra}
.data
value: .word 42
""")
        raw, labels = check(f"keep-got-{i}", [obj])
        require(got_target(raw, 243, labels["_start"]) == got_section(raw)[0], "unsafe rewrite")
    print("RV64 direct GOT loads, C.LI and ADDI limits, shared slots and guarded pairs passed")
