"""Audit independent linkers' placements and deliberately damaged load images."""

from pathlib import Path
import shutil
import struct

from link_arch_tools import assemble, distant, execute, word
from link_reference_tools import at, require, run, symbols, symbol_table


def stripped(image):
    data = bytearray(image)
    data[40:48] = bytes(8)
    data[58:64] = bytes(6)
    return data


def symbol_row(image, name):
    first, length, names = symbol_table(image)
    for pos in range(first, first + length, 24):
        i = names + struct.unpack_from("<I", image, pos)[0]
        if image[i:image.index(0, i)] == name:
            return pos
    raise AssertionError(name)


def executable_flags(image):
    start, = struct.unpack_from("<Q", image, 32)
    for i in range(struct.unpack_from("<H", image, 56)[0]):
        pos = start + 56*i
        if struct.unpack_from("<II", image, pos) == (1, 5):
            return pos + 4
    raise AssertionError("no executable PT_LOAD")


def audit_damage(ref, inputs, image, changes):
    for offset in changes:
        for flag, original in [("--audit", image), ("--audit-stripped", stripped(image))]:
            bad = bytearray(original)
            bad[offset] ^= 1
            Path("broken").write_bytes(bad)
            run(ref, flag, "broken", *inputs, failure="uncaught exception")


def inspect(ref, path, inputs, extra=()):
    run(ref, "--audit", path, *inputs)
    image = Path(path).read_bytes()
    Path("stripped").write_bytes(stripped(image))
    run(ref, "--audit-stripped", "stripped", *inputs)
    run(ref, "--audit", "stripped", *inputs, failure="uncaught exception")
    syms = {k: v[0] for k, v in symbols(path).items()}
    locations = [syms["_start"], syms["relay"], syms["answer"], syms["answer"]+4,
                 syms["value"], syms["value"]+8, *extra]
    audit_damage(ref, inputs, image, [18, 24, 48, executable_flags(image),
                                      *(at(image, a) for a in locations)])
    for off in [8, 16]:
        bad = bytearray(image)
        bad[symbol_row(image, b"relay")+off] ^= 1
        Path("misplaced").write_bytes(bad)
        run(ref, "--audit", "misplaced", *inputs, failure="uncaught exception")
    return syms


def audits(args):
    for target, call, relay, answer in [
        ("aarch64", "bl relay\nmov x8,#93\nsvc #0", "b answer", """
    adrp x3,value+8
    add x4,x3,:lo12:value+8
    ldr w0,[x4]
    ret
"""),
        ("riscv64", "call relay\n.p2align 3\nli a7,93\necall", "tail answer", """
.Laddr: auipc t0,%pcrel_hi(value+8)
    lw a0,%pcrel_lo(.Laddr)(t0)
    ret
"""),
    ]:
        qemu = shutil.which("qemu-" + target)
        sources = [
            ("caller", f".globl _start\n.type _start,%function\n_start: {call}\n.size _start,.-_start"),
            ("relay", f".globl relay\n.type relay,%function\nrelay: {relay}\n.size relay,.-relay"),
            ("answer", ".globl answer\n.type answer,%function\nanswer:\n" + answer),
            ("value", ".data\n.globl value\nvalue: .quad answer\n.word 42"),
        ]
        objects = [assemble(args.clang, target, "audit-" + name, src) for name, src in sources]
        for mode in (["", "--no-relax"] if target == "riscv64" else [""]):
            inputs = ["--gc-sections", *([mode] if mode else []), *objects]
            for name, tool in [("ref", args.ref), ("bald", args.bald), ("lld", args.lld)]:
                if not tool:
                    continue
                path = f"audit-{target}{mode}.{name}"
                run(tool, *([] if name == "ref" else ["-static"]), "-o", path, *inputs)
                syms = inspect(args.ref, path, inputs)
                if qemu:
                    execute(qemu, path, 42)
                if name != "ref":
                    require(syms["_start"] != 0x401000, "expected different placement")
                    run(args.ref, "--check", path, *inputs, failure="does not satisfy")
                if target == "riscv64":
                    if mode:
                        # A wider encoding is still valid with relaxation enabled.
                        run(args.ref, "--audit", path, "--gc-sections", *objects)
                    else:
                        run(args.ref, "--audit", path, "--no-relax", *inputs,
                            failure="uncaught exception")

        if target == "aarch64":
            inputs = [objects[0], distant(objects[1], 1 << 28), *objects[2:]]
            run(args.ref, "-o", "audit-veneer", *inputs)
            pc = symbols("audit-veneer")["_start"][0]
            via = pc + 4 * (word(Path("audit-veneer").read_bytes(), pc) & 0x3ffffff)
            inspect(args.ref, "audit-veneer", inputs, [via, via+4, via+8])
    print("Instruction audits at independent placements, stripped loads and damage checks passed")
