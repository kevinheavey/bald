"""Check static cross-links, instruction operands, execution and rejection paths."""

import argparse
from contextlib import chdir
import os
from pathlib import Path
import shutil
import struct
import tempfile

from link_arch_aarch64 import immediates
from link_arch_archive import archives
from link_arch_extended import extended
from link_arch_attributes import attributes
from link_arch_audit import audits
from link_arch_edits import edits
from link_arch_programs import programs
from link_arch_base import bases
from link_arch_continuations import continuations
from link_arch_empty import empty_loads
from link_arch_frame_scripts import script_frames
from link_arch_frames import frames
from link_arch_gnu import gnu_frames
from link_arch_frame_padding import frame_padding
from link_arch_gnu64 import gnu_cross
from link_arch_got import static_got
from link_arch_gotoff import got_offsets
from link_arch_isa import regions
from link_arch_islands import islands
from link_arch_literals import literals
from link_arch_leading import aligned_fallthrough, detours, leading
from link_arch_loongarch import loongarch64
from link_arch_metadata import metadata
from link_arch_offsets import offsets
from link_arch_global import global_choices
from link_arch_layout_search import layout_search
from link_arch_implicit import implicit_jumps
from link_arch_optimize import optimize
from link_arch_pairs import pairs
from link_arch_patch import patches
from link_arch_ppc64 import powerpc64le
from link_arch_relax import alignment, cascade, widths
from link_arch_returns import returns
from link_arch_riscv import addresses, compiler, control, differences
from link_arch_rv_range import rv_ranges
from link_arch_rv_relay import cross_relays, relays
from link_arch_rv_frame_ranges import rv_frame_ranges
from link_arch_rv_returns import rv_returns
from link_arch_rvgot import rv_got_pairs
from link_arch_tables import tables
from link_arch_veneers import veneers
from link_arch_packing import packed_archives
from link_arch_weak import weak_calls
from link_arch_overlay import overlays
from link_arch_script import script_data
from link_arch_script_relax import resized
from link_arch_tools import (assemble, compare, damage, distant, execute, reference, reject,
                             signed, word, word_at)
from link_reference_tools import at, require, run, symbol_table_header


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

    # Force a backward page reference and a nonzero immediate in both lows.
    Path("pages.ld").write_text("""
SECTIONS {
  . = 0x410040;
  .rw : { *(.data*) }
  . = 0x420000;
  .code : { *(.text*) }
}
""")
    args_ld = ["-T", "pages.ld", start, relay, answer, data]
    image, sym = reference(ref, "pages", 183, args_ld)
    pc = sym["answer"]
    require(sym["value"] == 0x410040 and word(image, pc) == 0x90ffff83, "backward ADRP")
    require(word(image, pc+4) == 0x91012064 and word(image, pc+12) == 0xb9404861, "scripted lows")
    if qemu:
        execute(qemu, "pages", 42)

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
    reject(ref, "overlapping input relocations", overlap, "--defsym=relay=0x402000")
    weak = obj("weak", ".globl _start\n.weak absent\n_start: b absent")
    reject(ref, "unresolved weak branch", weak)
    reject(ref, "unresolved", start)
    reject(ref, "unaligned", start, "--defsym=relay=0x401001")
    reject(ref, "ADRP out of range", start, relay, answer, "--defsym=value=0x200000000")
    reject(ref, "unaligned scaled", start, relay, answer, "--defsym=value=1")
    wrong = obj("wrong", ".globl _start\n_start: .word 0\n.reloc _start, R_AARCH64_CALL26, _start")
    reject(ref, "expected B or BL", wrong)
    bad = obj("bad", ".globl _start\n_start: nop\n.reloc _start, R_AARCH64_ADR_PREL_LO21, _start")
    reject(ref, "expected ADR", bad)
    x86 = assemble(args.clang, "x86_64", "x86", ".globl other\nother: ret")
    reject(ref, "unexpected ELF format or machine", start, x86)
    print("AArch64 instruction, GC, veneer and rejection checks passed", "with QEMU" if qemu else "(no QEMU)")


def riscv(args):
    ref = args.ref
    qemu = shutil.which("qemu-riscv64")

    def obj(name, source, *extra):
        return assemble(args.clang, "riscv64", name, source, "-march=rv64i", "-mabi=lp64", *extra)

    caller = """
.globl _start, resumed
.type _start,@function
_start:
    call first
resumed:
    call second
    li a7, 93
    ecall
.size _start, .-_start
.data
.globl pointer
pointer: .quad resumed
"""
    start = obj("rv-start", caller)
    fixed = obj("rv-fixed", caller, "-mno-relax")
    target = obj("rv-target", """
.globl first, second
first:
    li a0,41
    ret
second:
    addi a0,a0,1
    ret
""")
    for name, inputs, short in [
        ("relaxed", [start, target], True),
        ("negative", [target, start], True),
        ("fixed", [fixed, target], False),
        ("distant", [start, distant(target, 1 << 21)], False),
        ("mixed", [obj("mixed", caller.replace("resumed:", "resumed:\n.option norelax")), target], True),
    ]:
        image, sym = reference(ref, name, 243, inputs)
        pc = sym["_start"]
        for i, label in enumerate(["first", "second"]):
            require(pc == sym[["_start", "resumed"][i]], "call position")
            w = word(image, pc)
            if short and not (name == "mixed" and i):
                require(w & 0xfff == 0xef, "expected JAL ra")
                imm = (w >> 31 << 20) | (w & 0xff000) | ((w >> 20 & 1) << 11) | ((w >> 21 & 1023) << 1)
                dest = pc + signed(imm, 21)
                step = 4
            else:
                lower = word(image, pc + 4)
                require(w & 0xfff == 0x97 and lower & 0xfffff == 0x80e7, "expected AUIPC/JALR")
                dest = pc + signed(w & 0xfffff000, 32) + signed(lower >> 20, 12)
                step = 8
            require(dest == sym[label], "RISC-V call target")
            pc += step
        sizes = [int(line.split()[2]) for line in run("readelf", "-Ws", name).splitlines()
                 if line.endswith(" _start")]
        require(sizes == [pc + 8 - sym["_start"]], "stale symbol size")
        require(struct.unpack_from("<Q", image, at(image, sym["pointer"]))[0] == sym["resumed"],
                "stale label address")
        damage(ref, inputs, image, sym["_start"], sym["resumed"], sym["pointer"])
        compare(args, qemu, name, inputs, 42)

    # Restoring the first call moves the second beyond the negative JAL limit.
    image, sym = reference(ref, "cascade", 243, [
        start, "--defsym=first=0x600000", "--defsym=second=0x301004"])
    pc = sym["_start"]
    require(sym["resumed"] == pc + 8 and word(image, pc + 8) & 0xfff == 0x97,
            "call range was not rechecked after restoration")

    # No relaxation may discard a word carrying a label.
    pinned = obj("pinned", """
.globl _start, inside
_start: call first
.set inside, _start + 4
li a7,93
ecall
""")
    image, sym = reference(ref, "preserved", 243, [pinned, target])
    require(sym["inside"] == sym["_start"] + 4 and word(image, sym["_start"]) & 0xfff == 0x97,
            "relaxation dropped a symbol")

    relay = obj("rv-tail", """
.globl first
first: tail final
""")
    end = obj("rv-end", """
.globl final
final: li a0,42
ret
""")
    direct = obj("rv-jal", """
.globl _start
_start: jal ra, first
li a7,93
ecall
""")
    image, sym = reference(ref, "tail", 243, [direct, relay, end])
    require(word(image, sym["first"]) & 0xfff == 0x6f, "tail call changed link register")
    compare(args, qemu, "tail", [direct, relay, end], 42)
    reject(ref, "distant JAL", direct, "--defsym=first=0x501000")

    # The signed low half requires a carry into AUIPC.
    single = obj("single", ".globl _start\n_start: call first", "-mno-relax")
    image, sym = reference(ref, "carry", 243, [single, "--defsym=first=0x401800"])
    pc = sym["_start"]
    require(word(image, pc) == 0x1097 and word(image, pc+4) == 0x800080e7, "AUIPC carry")
    reject(ref, "AUIPC out of range", single, "--defsym=first=0x80400800")
    reject(ref, "invalid RV64 call", single, "--defsym=first=0x401002")
    wrong = obj("bad-pair", """.globl _start
_start: auipc ra,0
        jalr ra,t1,0
.reloc _start, R_RISCV_CALL_PLT, _start
""")
    reject(ref, "expected AUIPC/JALR", wrong)
    malformed = bytearray(Path(start).read_bytes())
    _, rows = symbol_table_header(malformed)
    relas = [struct.unpack_from("<Q", malformed, p + 24)[0]
             for p in rows if word_at(malformed, p + 4) == 4]
    pos = next(p for p in relas if word_at(malformed, p + 8) in (18, 19))
    require(word_at(malformed, pos + 32) == 51, "missing RELAX fixture")
    malformed[pos + 24] ^= 4
    Path("hint.o").write_bytes(malformed)
    reject(ref, "invalid relaxation hint", "hint.o", target)
    print("RV64I relaxation, symbol and rejection checks passed", "with QEMU" if qemu else "(no QEMU)")


def freestanding(args):
    # A compiler-generated, non-tail cross-object call saves and restores
    # the return address, including after removing the second RV instruction.
    for target, machine, flags, entry in [
        ("aarch64", 183, [], "bl answer\nmov x8,#93\nsvc #0"),
        ("riscv64", 243, ["-march=rv64i", "-mabi=lp64"], "call answer\nli a7,93\necall"),
    ]:
        name = "c-" + target
        inputs = [assemble(args.clang, target, name, ".globl _start\n_start: " + entry, *flags)]
        for func, source in [
            ("answer", "extern int value(void); int answer(void) { return value() + 1; }"),
            ("value", "int value(void) { return 41; }"),
        ]:
            path = name + "-" + func + ".o"
            run(args.clang, "--target=" + target + "-linux-gnu", *flags, "-O2", "-ffreestanding",
                "-fno-pic", "-fno-asynchronous-unwind-tables", "-fno-unwind-tables",
                "-c", "-x", "c", "-o", path, "-", source=source)
            inputs.append(path)
        reference(args.ref, name, machine, inputs)
        compare(args, shutil.which("qemu-" + target), name, inputs, 42)
    print("Freestanding C cross-object calls passed")


def cross_clang():
    # Lean prepends a bundled Clang that may lack the RISC-V target.
    for directory in os.get_exec_path():
        clang = shutil.which("clang", path=directory)
        if clang:
            targets = run(clang, "--print-targets")
            if "aarch64" in targets and "riscv64" in targets:
                return clang
    raise RuntimeError("set CLANG to a Clang with AArch64 and RISC-V support")


def add_emulators(directory):
    """Debian's static emulators have a suffix that the tests do not expect."""
    for target in ["aarch64", "riscv64", "loongarch64", "ppc64le"]:
        static = shutil.which(f"qemu-{target}-static")
        if static and not shutil.which(f"qemu-{target}"):
            Path(directory, f"qemu-{target}").symlink_to(static)
    os.environ["PATH"] += os.pathsep + directory


CHECKS = (
    aarch64,
    veneers,
    returns,
    continuations,
    islands,
    leading,
    detours,
    aligned_fallthrough,
    literals,
    immediates,
    loongarch64,
    powerpc64le,
    riscv,
    weak_calls,
    control,
    rv_ranges,
    relays,
    cross_relays,
    rv_frame_ranges,
    rv_returns,
    addresses,
    differences,
    compiler,
    alignment,
    offsets,
    regions,
    attributes,
    metadata,
    widths,
    bases,
    cascade,
    optimize,
    global_choices,
    layout_search,
    implicit_jumps,
    freestanding,
    frames,
    script_frames,
    gnu_frames,
    gnu_cross,
    frame_padding,
    archives,
    extended,
    static_got,
    rv_got_pairs,
    got_offsets,
    tables,
    patches,
    pairs,
    audits,
    programs,
    edits,
    empty_loads,
    packed_archives,
    script_data,
    overlays,
    resized,
)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--lld", default=shutil.which("ld.lld"))
    parser.add_argument("--clang", default=os.getenv("CLANG") or shutil.which("clang-22"))
    args = parser.parse_args()
    args.clang = args.clang or cross_clang()
    args.ref = args.ref.resolve()
    if args.bald:
        args.bald = args.bald.resolve()
    # Groups reuse short input and output names. The linker refuses to overwrite a file.
    with tempfile.TemporaryDirectory() as emulators:
        add_emulators(emulators)
        for check in CHECKS:
            with tempfile.TemporaryDirectory() as directory, chdir(directory):
                check(args)


if __name__ == "__main__":
    main()
