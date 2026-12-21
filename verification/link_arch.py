"""Check static cross-links, instruction operands, execution and rejection paths."""

import argparse
from contextlib import chdir
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

from link_reference_tools import at, require, run, symbols


def assemble(clang, target, name, source, *flags):
    path = name + ".o"
    run(clang, "--target=" + target + "-linux-gnu", *flags, "-c", "-x", "assembler",
        "-o", path, "-", source=source + "\n")
    return path


def distant(obj, alignment):
    """Force a separate, distant RX load without creating a large input file."""
    data = bytearray(Path(obj).read_bytes())
    shoff = struct.unpack_from("<Q", data, 40)[0]
    count = struct.unpack_from("<H", data, 60)[0]
    [text] = [p for p in range(shoff, shoff + 64 * count, 64)
              if struct.unpack_from("<Q", data, p + 8)[0] == 6 and
              struct.unpack_from("<Q", data, p + 32)[0]]
    struct.pack_into("<Q", data, text + 48, alignment)
    name = "far-" + obj
    Path(name).write_bytes(data)
    return name


def execute(qemu, path, expected):
    result = subprocess.run([qemu, path], capture_output=True, timeout=10)
    require((result.returncode, result.stdout, result.stderr) == (expected, b"", b""), (path, result))


def reference(ref, name, machine, inputs):
    run(ref, "-o", name, *inputs)
    run(ref, "--check", name, *inputs)
    image = Path(name).read_bytes()
    require(struct.unpack_from("<HH", image, 16) == (2, machine), name)
    addresses = {k: v[0] for k, v in symbols(name).items()}
    require(struct.unpack_from("<Q", image, 24)[0] == addresses["_start"], name)
    return image, addresses


def damage(ref, inputs, image, *addresses):
    for address in addresses:
        bad = bytearray(image)
        bad[at(image, address)] ^= 1
        Path("changed").write_bytes(bad)
        run(ref, "--check", "changed", *inputs, failure="does not satisfy")


def reject(ref, reason, *inputs):
    run(ref, "-o", "failed", *inputs, failure=reason)
    require(not Path("failed").exists(), "published failed link")


def compare(args, qemu, name, inputs, expected):
    if not qemu:
        return
    execute(qemu, name, expected)
    for tool, suffix in [(args.bald, ".bald"), (args.lld, ".lld")]:
        if tool:
            run(tool, "-static", "-o", name + suffix, *inputs)
            execute(qemu, name + suffix, expected)


def word(image, pc):
    return struct.unpack_from("<I", image, at(image, pc))[0]


def signed(x, bits):
    return x - (1 << bits) if x & (1 << (bits - 1)) else x


def aarch64(args):
    ref = args.ref
    qemu = shutil.which("qemu-aarch64")

    def obj(name, source):
        return assemble(args.clang, "aarch64", name, source)

    start = obj("start", """
.globl _start
_start:
    bl relay
    mov x8, #93
    svc #0
""")
    relay = obj("relay", """
.section .text.relay,"ax",%progbits
.globl relay
.type relay,%function
relay: b answer
""")
    answer = obj("answer", """
.section .text.answer,"ax",%progbits
.globl answer
.type answer,%function
answer:
    adrp x3, value+8
    add x4, x3, :lo12:value+8
    ldr w0, [x4]
    ldr w1, [x3, :lo12:value+8]
    add w0, w0, w1
    ret
""")
    data = obj("data", """
.data
.globl value
value: .quad answer
       .word 21
.section .data.dead,"aw",%progbits
.globl dead
dead: .word 0
""")
    far_relay = distant(relay, 1 << 28)
    cases = [
        ("forward", ["--gc-sections", start, relay, answer, data], None),
        ("backward", [data, answer, relay, start], None),
        ("far-call", [start, far_relay, answer, data], "_start"),
        ("far-jump", [data, answer, far_relay, start], "relay"),
    ]
    for name, inputs, far in cases:
        image, sym = reference(ref, name, 183, inputs)
        require(("dead" in sym) == ("--gc-sections" not in inputs), "GC")
        require(len(image) < 65536, "alignment gap materialized")
        for source, target, opcode in [("_start", "relay", 37), ("relay", "answer", 5)]:
            pc = sym[source]
            insn = word(image, pc)
            require(insn >> 26 == opcode, "B/BL opcode")
            dest = pc + 4 * signed(insn & 0x3ffffff, 26)
            if far == source:
                require(abs(pc - sym[target]) >= 1 << 27, "branch in range")
                require(dest % 8 == 0 and struct.unpack_from("<IIQ", image, at(image, dest)) ==
                        (0x58000050, 0xd61f0200, sym[target]), "veneer")
                damage(ref, inputs, image, dest, dest + 8)
            else:
                require(dest == sym[target], "wrong direct target")
        pc, value = sym["answer"], sym["value"]
        page = word(image, pc)
        imm = ((page >> 5 & 0x7ffff) << 2) | (page >> 29 & 3)
        require((pc & ~4095) + 4096 * signed(imm, 21) == (value + 8) & ~4095, "ADRP")
        require(word(image, pc + 4) == 0x91002064 and word(image, pc + 12) == 0xb9400861, "LO12")
        require(struct.unpack_from("<Q", image, at(image, value))[0] == pc, "ABS64")
        damage(ref, inputs, image, sym["_start"], pc, pc + 4, pc + 12, value)
        if far:
            if qemu:
                execute(qemu, name, 42)
        else:
            compare(args, qemu, name, inputs, 42)

    # S+A crosses a page, and the two rows are independent of each other.
    cross = obj("cross", """
.globl _start
_start:
    adrp x3, item+8
    add x4, x3, :lo12:item+8
""")
    image, sym = reference(ref, "cross-page", 183, [cross, "--defsym=item=0x401ffc"])
    pc = sym["_start"]
    require(pc == 0x401000 and word(image, pc) == 0xb0000003 and
            word(image, pc + 4) == 0x91001064, "page carry")

    # Last forward word and first overflow, using an absolute target.
    limit, sym = reference(ref, "limit", 183, [start, "--defsym=relay=0x8400ffc"])
    require(word(limit, sym["_start"]) == 0x95ffffff, "branch upper bound")
    beyond, sym = reference(ref, "beyond", 183, [start, "--defsym=relay=0x8401000"])
    require(word(beyond, sym["_start"]) == 0x94000004, "first veneer")

    overlap = obj("overlap", """
.globl _start
_start: bl relay
.reloc _start, R_AARCH64_CALL26, relay
""")
    reject(ref, "unrepresentable", overlap, "--defsym=relay=0x402000")
    weak = obj("weak", ".globl _start\n.weak absent\n_start: bl absent")
    reject(ref, "unresolved weak branch", weak)
    reject(ref, "unresolved", start)
    reject(ref, "unaligned", start, "--defsym=relay=0x401001")
    reject(ref, "ADRP out of range", start, relay, answer, "--defsym=value=0x200000000")
    reject(ref, "unaligned scaled", start, relay, answer, "--defsym=value=1")
    wrong = obj("wrong", ".globl _start\n_start: .word 0\n.reloc _start, R_AARCH64_CALL26, _start")
    reject(ref, "expected B or BL", wrong)
    bad = obj("bad", ".globl _start\n_start: adr x0, relay")
    reject(ref, "unsupported AArch64 relocation", bad, relay, answer, data)
    x86 = assemble(args.clang, "x86_64", "x86", ".globl other\nother: ret")
    reject(ref, "unexpected ELF format or machine", start, x86)
    print("AArch64 instruction, GC, veneer and rejection checks passed", "with QEMU" if qemu else "(no QEMU)")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--lld", default=shutil.which("ld.lld"))
    parser.add_argument("--clang", default=os.getenv("CLANG") or shutil.which("clang-22") or "clang")
    args = parser.parse_args()
    args.ref = args.ref.resolve()
    if args.bald:
        args.bald = args.bald.resolve()
    with tempfile.TemporaryDirectory() as directory, chdir(directory):
        aarch64(args)


if __name__ == "__main__":
    main()
