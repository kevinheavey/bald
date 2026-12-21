"""Recover labels preceded by both alignment padding and variable-width calls."""

from pathlib import Path
import shutil

from link_arch_audit import audit_damage, stripped
from link_arch_riscv import rv_object
from link_arch_tools import execute, reference
from link_reference_tools import at, require, run, symbols


def inspect(args, qemu, name, inputs, shortened):
    run(args.ref, "--audit", name, *inputs)
    data = Path(name).read_bytes()
    Path("stripped-offsets").write_bytes(stripped(data))
    run(args.ref, "--audit-stripped", "stripped-offsets", *inputs)
    names = symbols(name)
    start, fn = names["_start"][0], names["answer"][0]
    if shortened is not None:
        require((start % 16, fn % 16) == ((4, 2) if shortened else (8, 8)),
                "wrong offset after ALIGN and a call")
    audit_damage(args.ref, inputs, data, [24, at(data, start-2), at(data, fn-2)])
    if qemu:
        execute(qemu, name, 42)


def offsets(args):
    qemu = shutil.which("qemu-riscv64")
    # GNU as can reserve padding even before the first symbol. Spell
    # that reservation explicitly with either integrated assembler.
    prefix = """
.option rvc
.option norelax
.p2align 4
.option relax
.reloc ., R_RISCV_ALIGN, 14
.2byte 1
.word 0x13,0x13,0x13
"""
    fn = rv_object(args, "offset-fn", prefix + """
    tail answer
.globl answer
.type answer,@function
answer:
    li a0,42
    ret
.size answer,.-answer
""")
    for i, transfer in enumerate(["call answer", """
.Lslot: auipc t0,%got_pcrel_hi(answer)
    ld t0,%pcrel_lo(.Lslot)(t0)
    jalr t0
"""]):
        main = rv_object(args, "offset-main", prefix + f"""
    call _start
.globl _start
.type _start,@function
_start:
    {transfer}
    li a7,93
    ecall
.size _start,.-_start
""")
        for flag in ["--no-relax", "--relax"]:
            inputs = [flag, "--gc-sections", *([main, fn] if i else [fn, main])]
            name = f"moved-entry-{i}{flag}"
            reference(args.ref, name, 243, inputs)
            inspect(args, qemu, name, inputs, flag == "--relax")
            for tool in [args.bald, args.lld]:
                if tool:
                    run(tool, "-static", "-o", "external-offsets", *inputs)
                    inspect(args, qemu, "external-offsets", inputs, None)
    print("RV64 entry, branch and GOT discovery after alignment and call relaxation passed")
