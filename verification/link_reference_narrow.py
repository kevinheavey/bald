"""Byte and halfword x86-64 relocations in loaded code and data."""

from pathlib import Path
import struct

from link_reference_static import images
from link_reference_tools import assemble, at, execute, named_sections, require, run, symbols


def without_sections(image):
    data = bytearray(image)
    struct.pack_into("<Q", data, 40, 0)
    struct.pack_into("<HHH", data, 58, 0, 0, 0)
    path = Path("narrow-no-sections")
    path.write_bytes(data)
    return path


def signed_limits(ref, producers):
    # The short branch and the final halfword are the only edges to an
    # archive member. All the local PC-relative endpoints use real RELAs.
    entry = assemble("short-branch", """
        .weak nothing
        .globl _start
        _start: .byte 0xeb, finish-.-1
        .byte small, small-383
        .word large, large-98303
        .byte nothing+250
        .word nothing-17
        .reloc ., R_X86_64_PC8, _start-117
        .byte 0
        .reloc ., R_X86_64_PC8, _start+139
        .byte 0
        .reloc ., R_X86_64_PC16, _start-32755
        .word 0
        .reloc ., R_X86_64_PC16, _start+32782
        .word 0
        .word finish-.
    """)
    values = assemble("short-limits", ".global small,large; small=255; large=65535")
    finish = assemble("short-finish", """
        .global finish
        finish: mov $42,%edi; mov $60,%eax; syscall
    """)
    run("ar", "rcs", "short-branch.a", finish)
    args = ["--gc-sections", entry, values, "short-branch.a"]
    copies = images(ref, producers, "narrow", args, 42)
    for _, path in copies:
        names = symbols(path)
        first = names["_start"][0]
        delta = names["finish"][0] - first
        data = path.read_bytes()
        pos = at(data, first)
        expected = struct.pack("<BbBbHhBhbbhhh", 0xeb, delta-2, 255, -128, 65535, -32768,
                               250, -17, -128, 127, -32768, 32767, delta-17)
        require(data[pos:pos+len(expected)] == expected, (path, expected))
        run(ref, "--audit-stripped", without_sections(data), *args)
    original = copies[0][1]
    base = symbols(original)["_start"][0]
    raw = original.read_bytes()
    for i in (1, 2, 3, 4, 5, 7, 11, 13, 14, 18):
        bad = bytearray(raw)
        bad[at(bad, base+i)] ^= 1
        Path("wrong-narrow").write_bytes(bad)
        run(ref, "--check", "wrong-narrow", *args, failure="does not satisfy")
        run(ref, "--audit", "wrong-narrow", *args, failure="do not implement")
        run(ref, "--audit-stripped", without_sections(bad), *args, failure="uncaught exception")
    fixed = Path("short-repaired")
    run(ref, "--repair", "wrong-narrow", "-o", fixed, *args)
    require(fixed.read_bytes() == raw, "stale halfword survived repair")
    execute(fixed, 42)

    # The static PIE carries only displacements and fixed absolute values.
    pie = Path("short-pie")
    run(ref, "-o", pie, "-static-pie", *args)
    execute(pie, 42)
    run(ref, "--check", pie, "-static-pie", *args)
    run(ref, "--audit", pie, "-static-pie", *args)
    run(ref, "--audit-stripped", without_sections(pie.read_bytes()), "-static-pie", *args)

    obj = bytearray(Path(entry).read_bytes())
    sec, = named_sections(obj, ".rela.text")
    offset, length = struct.unpack_from("<QQ", obj, sec+24)
    require(length == 12*24, "assembler folded boundary rows")
    for n, error in ((16, "unrepresentable"), (18, "out-of-section relocation")):
        struct.pack_into("<Q", obj, offset+length-24, n)
        Path("short-invalid.o").write_bytes(obj)
        run(ref, "-o", "wrong-span", "short-invalid.o", values, "short-branch.a", failure=error)


def repair_signs(ref):
    obj = assemble("ambiguous", """
        .globl _start, slot
        _start: mov $42,%edi; mov $60,%eax; syscall
        slot: .byte x
        .word y
        .reloc ., R_X86_64_8, 11
        .byte 0
        .reloc ., R_X86_64_16, -12
        .word 0
    """)
    previous = None
    for i, (x, y) in enumerate([(-1, -1), (255, 65535), (42, 256), (-128, -32768)]):
        values = assemble("short-values", f".global x,y; x={x}; y={y}")
        path = Path(f"sign-{i}")
        run(ref, "-o", path, obj, values)
        run(ref, "--check", path, obj, values)
        run(ref, "--audit", path, obj, values)
        raw = path.read_bytes()
        run(ref, "--audit-stripped", without_sections(raw), obj, values)
        pos = at(raw, symbols(path)["slot"][0])
        expected = struct.pack("<BHBh", x % 256, y % 65536, 11, -12)
        require(raw[pos:pos+6] == expected, (x, y, raw[pos:pos+6]))
        if previous:
            fixed = Path(f"repaired-sign-{i}")
            run(ref, "--repair", previous, "-o", fixed, obj, values)
            require(fixed.read_bytes() == raw, (x, y, "repair differs from fresh link"))
        previous = path


def ranges(ref):
    for code, low, high in (("8", -128, 255), ("16", -32768, 65535),
                            ("PC8", -128, 127), ("PC16", -32768, 32767)):
        size = 1 if code.endswith("8") else 2
        for x in (low-1, high+1):
            name = "_start" if code.startswith("PC") else "nothing"
            obj = assemble("out-of-range", f"""
                .globl _start
                .weak nothing
                _start: .reloc ., R_X86_64_{code}, {name}{x:+}
                .zero {size}
            """)
            run(ref, "-o", "overflow", obj, failure="unrepresentable")
        name = "nothing" if code.startswith("PC") else "_start"
        obj = assemble("pie-invalid", f"""
            .globl _start
            .weak nothing
            _start: .reloc ., R_X86_64_{code}, {name}
            .zero {size}
        """)
        reason = "PC-relative use of a fixed address" if code.startswith("PC") else "narrow absolute"
        run(ref, "-o", "bad-pie", "-static-pie", obj, failure=reason)


def check_narrow(ref, producers):
    signed_limits(ref, producers)
    repair_signs(ref)
    ranges(ref)
    print("Checked x86-64 byte and halfword branches, absolute fields, repair and range limits.")
