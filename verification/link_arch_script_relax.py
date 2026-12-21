"""SECTIONS captures and data commands follow the final instruction layout."""

from pathlib import Path
import shutil
import struct

from link_arch_audit import audit_damage, stripped, symbol_row
from link_arch_tools import assemble, execute, reference, reject
from link_reference_tools import at, require, run, symbols


def inspect(args, target, path, options, expected):
    data = Path(path).read_bytes()
    names = symbols(path)
    start, limit, span, raw, refs = [names[key][0] for key in ("begin", "limit", "span", "rawend", "refs")]
    require(start == 0x440000 and limit == start+expected and span == expected, "stale text size")
    require(raw == names["origin"][0] == (start+24 if target == "aarch64" else limit),
            "stale input symbol")
    values = struct.unpack_from("<QQQQIQ", data, at(data, refs))
    require(values == (start, limit, span, limit, span, raw), "relocated and generated words")
    if qemu := shutil.which("qemu-" + target):
        execute(qemu, path, expected if target == "aarch64" else 42)

    # An audit with relaxation permitted must also measure an unshortened
    # external call at its observed size.
    run(args.ref, "--audit", path, *options)
    Path("resized-stripped").write_bytes(stripped(data))
    run(args.ref, "--audit-stripped", "resized-stripped", *options)
    audit_damage(args.ref, options, data, [at(data, refs+i) for i in (8, 16, 24, 32, 36)])
    wrong = bytearray(data)
    wrong[symbol_row(data, b"span")+8] ^= 4
    Path("stale-span").write_bytes(wrong)
    run(args.ref, "--audit", "stale-span", *options, failure="stale absolute assignment")


def resized(args):
    script = Path("resized.ld")
    source = """
SECTIONS {
  . = 0x440000;
  .text : { begin = .; *(.text*) limit = .; }
  span = limit - begin;
  origin = ABSOLUTE(rawend);
  . = ALIGN(0x1000);
  .rodata : { KEEP(*(.rodata*)) QUAD(limit) LONG(span) QUAD(origin) }
}
"""
    refs = """
.section .rodata.refs,"a"
.globl refs
refs: .quad begin,limit,span
"""
    arm = assemble(args.clang, "aarch64", "script-veneer", """
.globl _start,rawend
_start:
    adrp x1,refs
    add x1,x1,:lo12:refs
    ldr w0,[x1,#16]
    mov x8,93
    svc #0
    bl outside
rawend:
""" + refs)
    start = assemble(args.clang, "riscv64", "script-caller", """
.globl _start
_start:
    call fun
    li a7,93
    ecall
""" + refs)
    fn = assemble(args.clang, "riscv64", "script-callee", """
.globl fun,rawend
fun: li a0,42
    ret
rawend:
""")
    for target, machine, objects, sizes in [
        ("aarch64", 183, [arm, "--defsym=outside=0x21000000"], [40, 40]),
        ("riscv64", 243, [start, fn], [18, 22]),
    ]:
        script.write_text(source)
        options = ["--gc-sections", "-T", script, *objects]
        for flag, expected in zip(["--relax", "--no-relax"], sizes):
            path = f"resized-{target}{flag}"
            reference(args.ref, path, machine, [flag, *options])
            inspect(args, target, path, ["--relax", *options], expected)
            for tool in [args.bald, args.lld]:
                if tool:
                    run(tool, "-static", "-o", "resized-other", flag, *options)
                    inspect(args, target, "resized-other", ["--relax", *options], expected)

        # The input size fails this assertion, but the final size passes.
        assertion = f'limit = .; ASSERT(. == begin + {sizes[0]}, "width");'
        script.write_text(source.replace("limit = .;", assertion))
        path = f"assert-final-{target}"
        reference(args.ref, path, machine, options)
        run(args.ref, "--audit-stripped", path, *options)

    # A data command can depend on the edited size without defining
    # any script symbols at all.
    plain = assemble(args.clang, "riscv64", "script-plain", """
.globl _start
_start:
    call fun
    li a7,93
    ecall
.data
.globl marker
marker: .word 0
""")
    script.write_text("""
SECTIONS {
  . = 0x440000;
  .text : { *(.text*) }
  . = ALIGN(0x1000);
  .data : { *(.data*) QUAD(SIZEOF(.text)) }
}
""")
    options = ["-T", script, plain, fn]
    data, names = reference(args.ref, "size-only", 243, options)
    require(struct.unpack_from("<Q", data, at(data, names["marker"]+4))[0] == 18,
            "SIZEOF used the input size")
    for tool in [args.bald, args.lld]:
        if tool:
            run(tool, "-static", "-o", "other-size", *options)
            run(args.ref, "--audit", "other-size", *options)
            run(args.ref, "--audit-stripped", "other-size", *options)

    # A 16-byte layout supplies 42, allowing removal of LUI. A 12-byte
    # layout supplies 16426 and needs the LUI back.
    cycle = assemble(args.clang, "riscv64", "cycle", """
.globl _start
_start:
    lui a0,%hi(amount)
    addi a0,a0,%lo(amount)
    li a7,93
    ecall
""", "-march=rv64i", "-mabi=lp64")
    script.write_text("""
SECTIONS {
  . = 0x440000;
  .text : { begin = .; *(.text) limit = .; }
  amount = 42 + (16 - (limit - begin)) * 4096;
}
""")
    options = ["-T", script, cycle]
    reject(args.ref, "cyclic architecture script values", *options)
    _, names = reference(args.ref, "cycle-fixed", 243, ["--no-relax", *options])
    require(names["amount"] == 42, "wrong value for fixed-size code")
    run(args.ref, "--audit", "cycle-fixed", *options)
    if qemu := shutil.which("qemu-riscv64"):
        execute(qemu, "cycle-fixed", 42)
    print("Script values follow AArch64 veneers and RV64 edits, cyclic layouts rejected")
