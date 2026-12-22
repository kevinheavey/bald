"""AAELF64 instruction replacement after resolution, including CALL26."""

from pathlib import Path
import shutil
import struct
import subprocess

from link_arch_audit import audit_damage, stripped
from link_arch_pairs import section_names
from link_arch_tools import assemble, damage, execute, reference, reject, word
from link_arch_veneers import target
from link_reference_tools import at, require, run, symbol_table_header, symbols


def records(obj):
    image = bytearray(Path(obj).read_bytes())
    _, sections = symbol_table_header(image)
    [rela] = [s for s in sections if struct.unpack_from("<I", image, s+4)[0] == 4]
    off, size = struct.unpack_from("<QQ", image, rela+24)
    return image, range(off, off+size, 24)


def retag(obj, old, new):
    image, rows = records(obj)
    changed = 0
    for row in rows:
        if struct.unpack_from("<I", image, row+8)[0] == old:
            struct.pack_into("<I", image, row+8, new)
            changed += 1
    require(changed, (obj, old))
    if new == 316:
        # The order in which .reloc and instruction fixups are emitted
        # differs between Clang versions. AAELF64 puts replacements last.
        entries = [image[row:row+24] for row in rows]
        entries.sort(key=lambda entry: struct.unpack_from("<I", entry, 8)[0] == 316)
        for row, entry in zip(rows, entries):
            image[row:row+24] = entry
    Path(obj).write_bytes(image)
    return obj


def patches(args):
    qemu = shutil.which("qemu-aarch64")

    def obj(name, code):
        return assemble(args.clang, "aarch64", "patch-" + name, code)

    def patch(name, code):
        # Clang 18 can write the same symbol and addend using ABS32.
        return retag(obj(name, code.replace("PATCHINST", "R_AARCH64_ABS32")), 258, 316)

    def inspect(name, inputs, expected, form):
        raw = Path(name).read_bytes()
        pc = symbols(name)["site"][0]
        if form is None:
            require(target(raw, pc) == symbols(name)["gone"][0], "lost CALL26")
        else:
            require(word(raw, pc) == form, "wrong patched instruction")
        run(args.ref, "--audit", name, *inputs)
        Path("patch-stripped").write_bytes(stripped(raw))
        run(args.ref, "--audit-stripped", "patch-stripped", *inputs)
        audit_damage(args.ref, inputs, raw, [at(raw, pc)])
        if qemu:
            execute(qemu, name, expected)

    def link(suffix, inputs, expected, form):
        path = "patched-" + suffix
        raw, labels = reference(args.ref, path, 183, inputs)
        inspect(path, inputs, expected, form)
        damage(args.ref, inputs, raw, labels["site"])

    # An intervening ADR relocation also locates the callee after
    # suppression of the BL, even without section headers or symbols.
    def call(binding):
        return patch(binding, f"""
.globl _start,site
.{binding} op
_start:
    mov w0,#42
site:
    .reloc site, PATCHINST, op+3
    bl gone
    adr x9,gone
    mov w8,#93
    svc #0
""")

    strong, weak = call("globl"), call("weak")
    gone = obj("callee", """
.globl gone
.type gone,%function
gone:
    mov w0,#21
    ret
""")
    nop = 0xd503201f
    absolute = obj("absolute", ".globl op\n.set op,0xd503201c")
    active = [strong, gone, absolute]
    missing = [weak, gone]
    link("absolute", active, 42, nop)
    link("missing", missing, 21, None)
    link("defined", ["--defsym=op=0xd503201c", "--no-relax", strong, gone], 42, nop)
    run("ar", "rcs", "libpatch.a", absolute)
    link("archive", ["--gc-sections", strong, gone, "libpatch.a"], 42, nop)
    if args.lld:
        probe = subprocess.run([args.lld, "-static", "-o", "patch-lld", *active],
                               capture_output=True, text=True, timeout=30)
        if probe.returncode and "unknown relocation (316)" in probe.stderr:
            print("LLD lacks AArch64 PATCHINST")
        else:
            require(probe.returncode == 0, probe.stderr)
            inspect("patch-lld", active, 42, nop)
            run(args.lld, "-static", "-o", "patch-weak-lld", *missing)
            inspect("patch-weak-lld", missing, 21, None)

    # Neither part of an overridden GOT pair needs a slot. A surviving
    # weak load would force one, even with the optimizer enabled.
    pair = patch("pair", """
.globl _start,site,op
.weak missing
_start:
    mov w0,#42
site:
    .reloc ., PATCHINST, op+3
    adrp x5,:got:missing
    .reloc ., PATCHINST, op+3
    ldr x5,[x5,:got_lo12:missing]
    mov w8,#93
    svc #0
""")
    for mode in ("--relax", "--no-relax"):
        name = "patched-pair" + mode
        inputs = [mode, pair, absolute]
        raw, labels = reference(args.ref, name, 183, inputs)
        require(b".got" not in section_names(raw), "overridden GOT slot")
        require(word(raw, labels["site"]+4) == nop, "surviving GOT load")
        inspect(name, inputs, 42, nop)

    edges = patch("edges", """
.globl _start,site,lo,hi
_start:
site:
    .reloc ., PATCHINST, 0xd503201f
    mov w0,#21
    mov w8,#93
    svc #0
    .reloc ., PATCHINST, lo-1
    .word -1
    .reloc ., PATCHINST, hi+1
    .word 0
""")
    limits = ["--defsym=lo=1", "--defsym=hi=0xfffffffe", edges]
    raw, labels = reference(args.ref, "patched-edges", 183, limits)
    inspect("patched-edges", limits, 21, 0x528002a0)
    require(word(raw, labels["site"]+12) == 0 and
            word(raw, labels["site"]+16) == 0xffffffff, "unsigned word limits")

    # Each PATCHINST starts a fresh expression. Last resolved wins.
    sequence = patch("sequence", """
.globl _start,site,one,two
.weak absent
_start:
site:
    .reloc site, PATCHINST, one
    .reloc site, PATCHINST, two-4
    .reloc site, PATCHINST, absent
    brk #0
    mov w8,#93
    svc #0
""")
    link("sequence", ["--defsym=one=0x528002a0", "--defsym=two=0x52800544", sequence],
         42, 0x52800540)
    # A sizing pass starts with provisional zeroes. Check the signed
    # addends and the symbol's section index at the measured values.
    script = Path("patch.ld")
    script.write_text("""
SECTIONS {
    . = 0x480000;
    .text : { *(.text) }
    one = 0x528002a0;
    two = 0x52800544;
}
""")
    link("script", ["-T", script, sequence], 42, 0x52800540)
    script.write_text("""
SECTIONS { . = 0x480000; .text : { one = .; *(.text) } two = 0x52800544; }
""")
    reject(args.ref, "absolute PATCHINST", "-T", script, sequence)
    reject(args.ref, "absolute PATCHINST", "--defsym=one=0x100000000",
           "--defsym=two=0x52800544", sequence)
    reject(args.ref, "absolute PATCHINST", "--defsym=one=0", "--defsym=two=3", sequence)
    relative = obj("relative", ".globl op\nop: nop")
    reject(args.ref, "absolute PATCHINST", strong, gone, relative)
    reject(args.ref, "unresolved symbol", strong, gone)
    wrong = patch("unaligned", """
.globl _start,op
_start:
    nop
    .byte 0
    .reloc ., PATCHINST, op
    .word 0
""")
    reject(args.ref, "unaligned PATCHINST", wrong, absolute)
    wide = patch("wide", """
.globl _start,op
_start:
    .reloc ., PATCHINST, op
    .xword gone
""")
    reject(args.ref, "patch width mismatch", wide, gone, absolute)
    image, rows = records(strong)
    first, last = rows[0], rows[-1]
    require(struct.unpack_from("<I", image, first+8)[0] == 283 and
            struct.unpack_from("<I", image, last+8)[0] == 316, "expected late patch")
    image[first:first+24], image[last:last+24] = image[last:last+24], image[first:first+24]
    Path("early-patch.o").write_bytes(image)
    reject(args.ref, "overlapping input", "early-patch.o", gone, absolute)

    # Both NONE encodings retain marker edges and write no bytes.
    marker = obj("none", """
.globl _start,kept
_start:
    mov w0,#42
    mov w8,#93
    svc #0
    .reloc ., R_AARCH64_NONE, kept
""")
    keep = obj("keep", ".globl kept\nkept: ret")
    inputs = ["--gc-sections", marker, keep]
    before, syms = reference(args.ref, "patch-none", 183, inputs)
    require("kept" in syms, "marker did not retain callee")
    retag(marker, 0, 256)
    after, _ = reference(args.ref, "patch-legacy", 183, inputs)
    require(before == after, "legacy NONE changed the image")
    image, rows = records(marker)
    struct.pack_into("<Q", image, rows[0], 13)
    Path("bad-marker.o").write_bytes(image)
    reject(args.ref, "out-of-section marker", "bad-marker.o", keep)
    print("AArch64 PATCHINST, overridden calls, absolute inputs and both NONE codes passed")
