"""ROM overlays use the same VMA but occupy separate file and load ranges."""

from math import gcd
from pathlib import Path
import shutil
import struct

from link_reference_overlay_banks import check_banks
from link_reference_overlay_switch import check_switch
from link_reference_phdr import without_sections
from link_reference_tools import assemble, named_sections, require, run, symbols


SOURCE = """
    .globl _start, afunc, bfunc, tail
    .text
    _start:
        mov $afunc,%ecx
        mov $bfunc,%edx
        mov $60,%eax
        mov $42,%edi
        syscall
    .section .fast,"ax",@progbits
    afunc: mov $33,%eax; ret
    .section .slow,"ax",@progbits
    bfunc: mov $47,%eax; ret
    .space 10,0x90
    .section .last,"a",@progbits
    tail: .quad afunc
          .quad bfunc
"""

TABLE = """
SECTIONS {
  .text 0x410000 : { *(.text) }
  OVERLAY 0x420000 : NOCROSSREFS AT(0x520000) {
    .fast { *(.fast) }
    .slow { *(.slow) }
  }
  after = .;
  .last 0x430000 : AT(0x530000) { *(.last) }
}
"""

BANKS = """
MEMORY {
  RES (rx) : ORIGIN = 0x410000, LENGTH = 0x8000
  RAM (rwx) : ORIGIN = 0x420000, LENGTH = 16
  ROM (r) : ORIGIN = 0x520000, LENGTH = 22
  LAST (r) : ORIGIN = 0x430000, LENGTH = 0x1000
}
""" + (TABLE.replace(" AT(0x520000)", "").replace("  }\n", "  } >RAM AT>ROM\n")
       .replace("*(.text) }", "*(.text) } >RES").replace("*(.last) }", "*(.last) } >LAST"))


def inspect_overlay(path, first=".fast", markers=False, load_base=0x520000):
    raw = path.read_bytes()
    syms = symbols(path)
    require(syms["afunc"][0] == syms["bfunc"][0] == 0x420000, "different overlay VMAs")
    require(syms["after"][0] == 0x420010, "dot did not advance to the largest end")
    phoff, = struct.unpack_from("<Q", raw, 32)
    n, = struct.unpack_from("<H", raw, 56)
    loads = [p for p in range(phoff, phoff+56*n, 56) if struct.unpack_from("<I", raw, p)[0] == 1]
    storage = {}
    payloads = {".fast": bytes.fromhex("b821000000c3"),
                ".slow": bytes.fromhex("b82f000000c3") + bytes([0x90])*10}
    lma = load_base
    # Model a copy into a 16-byte RAM window, using the PHDRs alone.
    ram = bytearray(16)
    for name in (first, ".slow" if first == ".fast" else ".fast"):
        [h] = [p for p in loads if struct.unpack_from("<Q", raw, p+24)[0] == lma]
        f, v, _, n, m = struct.unpack_from("<5Q", raw, h+8)
        [sh] = named_sections(raw, name)
        require((v, n, m) == (0x420000, len(payloads[name]), len(payloads[name])), name)
        require(struct.unpack_from("<3Q", raw, sh+16) == (v, f, n), (name, "wrong ROM source"))
        ram[:n] = raw[f:f+n]
        require(ram[:n] == payloads[name], (name, "copied different overlay"))
        if markers:
            require(syms["__load_start_" + name[1:]][0] == lma, (name, "start"))
            require(syms["__load_stop_" + name[1:]][0] == lma+n, (name, "end"))
        storage[name] = h, f, sh
        lma += n
    [last] = named_sections(raw, ".last")
    pos, = struct.unpack_from("<Q", raw, last+24)
    require(struct.unpack_from("<QQ", raw, pos) == (0x420000, 0x420000), "relocation used an LMA")
    if markers:
        bounds = (load_base, load_base+6, load_base+6, load_base+22)
        require(struct.unpack_from("<4Q", raw, pos+16) == bounds, "wrong load boundary relocations")
    return raw, storage


def check_overlay_alignment(ref, gnu, script):
    source = """
        .globl _start, a, b, c, d
        .text
        _start: ret
        .section .fast.1,"a",@progbits
        .p2align 6
        a: .byte 1, 2, 3
        .section .fast.2,"a",@progbits
        .p2align 6
        b: .byte 4, 5
        .section .slow.1,"a",@progbits
        .p2align 4
        c: .byte 6, 7
        .section .slow.2,"a",@progbits
        .p2align 7
        d: .byte 8, 9, 10
        .section .last,"a",@progbits
        .quad a, b, c, d, __load_start_slow, __load_stop_slow
    """
    obj = assemble("overlay-align", source)
    large = assemble("overlay-large", source.replace(".p2align 6", ".p2align 14")
                     .replace(".p2align 7", ".p2align 13"))
    layout = TABLE.replace("*(.fast)", "*(.fast.*)").replace("*(.slow)", "*(.slow.*)")
    layout = layout.replace("  }\n", "  } =0x0145,\n")
    cases = [(obj, 4, 0x420000, [64, 128]), (large, 4, 0x420010, [16384, 8192]),
             (obj, 8, 0x420000, [64, 128])]
    for idx, (source, width, addr, original) in enumerate(cases):
        args = ["-T", script, source]
        script.write_text(layout.replace("0x420000", hex(addr))
                          .replace("AT(0x520000)", f"AT(0x520000) SUBALIGN(2 * {width//2})"))
        for i, tool in enumerate([[ref], gnu[0]]):
            image = Path(f"overlay-align-{idx}-{i}")
            run(*tool, "-o", image, *args)
            raw, names = image.read_bytes(), symbols(image)
            require(names["after"][0] == addr+width+3, "wrong overlay window")
            require(names["__load_start_slow"][0] == 0x520000+width+2, "wrong slow load")
            require(names["__load_stop_slow"][0] == 0x520000+2*width+5, "wrong ROM end")
            sections, segments = [], []
            phoff, = struct.unpack_from("<Q", raw, 32)
            count, = struct.unpack_from("<H", raw, 56)
            for name, first, second in [(".fast", b"\x01\x02\x03", b"\x04\x05"),
                                        (".slow", b"\x06\x07", b"\x08\x09\x0a")]:
                [sh] = named_sections(raw, name)
                v, off, n = struct.unpack_from("<3Q", raw, sh+16)
                [ph] = [p for p in range(phoff, phoff+56*count, 56)
                        if struct.unpack_from("<I", raw, p)[0] == 1 and
                        struct.unpack_from("<Q", raw, p+8)[0] == off]
                sections.append(sh+48)
                segments.append(ph+48)
                require(v == addr, "wrong overlay VMA")
                fill = (bytes.fromhex("0145")*width)[:width-len(first)]
                require(raw[off:off+n] == first + fill + second, "lost member SUBALIGN or fill")
            # GNU ld 2.42 retains the input alignment in the program table.
            # Section headers can only advertise a divisor of the shared VMA.
            actual = [struct.unpack_from("<Q", raw, pos)[0] for pos in sections + segments]
            modern = [width, width, 4096, 4096]
            legacy = [gcd(addr, a) for a in original] + [max(4096, a) for a in original]
            require(actual == modern or i and actual == legacy, (image, "alignment", actual))
            run(ref, "--audit", image, *args)
            run(ref, "--audit-stripped", without_sections(raw), *args)
            if i or width != 4:
                continue
            edited = Path("overlay-headers")
            data = bytearray(raw)
            for pos, a in zip(sections, legacy):
                struct.pack_into("<Q", data, pos, a)
            edited.write_bytes(data)
            if source == obj:
                run(ref, "--audit", edited, *args)
                run(ref, "--check", edited, *args, failure="overlay layout")
                for value in [width, 32]:
                    struct.pack_into("<Q", data, sections[0], value)
                    edited.write_bytes(data)
                    run(ref, "--audit", edited, *args, failure="directory")
            else:
                # Mixing conventions, then claiming large segment alignments
                # without moving the file offsets, must both fail.
                run(ref, "--audit", edited, *args, failure="directory")
                for pos, a in zip(segments, original):
                    struct.pack_into("<Q", data, pos, a)
                edited.write_bytes(data)
                run(ref, "--audit", edited, *args, failure="load map")
                run(ref, "--audit-stripped", without_sections(data), *args, failure="load map")
    old, new = Path("overlay-align-0-0"), Path("overlay-align-2-0")
    run(ref, "--audit", old, *args, failure="")
    run(ref, "--audit-stripped", without_sections(old.read_bytes()), *args, failure="")
    run(ref, "--repair", old, "-o", "overlay-realigned", *args)
    require(Path("overlay-realigned").read_bytes() == new.read_bytes(), "stale member after SUBALIGN")
    return len(cases), 5


def check_overlay(ref, gnu):
    script = Path("rom.ld")
    obj = assemble("overlay", SOURCE)
    markers = assemble("overlay-symbols", SOURCE + """
        .quad __load_start_fast, __load_stop_fast, __load_start_slow, __load_stop_slow
    """)
    external, changes = check_overlay_alignment(ref, gnu, script)
    default = TABLE.replace(" AT(0x520000)", "")
    cases = [(TABLE, obj), (BANKS, obj), (TABLE, markers), (BANKS, markers), (default, obj)]
    for index, (src, source) in enumerate(cases):
        script.write_text(src)
        args = ["-T", script, source]
        # Bald and LLD support explicit placements. GNU ld also supplies
        # the load symbols on demand. LLD rejects the AT> form here.
        family = [[ref], *(gnu[:1] if source == markers else gnu)]
        if index == 0 and (lld := shutil.which("ld.lld")):
            family.append([lld, "-static", "--build-id=none", "-e", "_start"])
        for i, tool in enumerate(family):
            image = Path(f"overlay-rom-{index}-{i}")
            run(*tool, "-o", image, *args)
            raw, _ = inspect_overlay(image, markers=source == markers,
                                     load_base=0x420000 if src == default else 0x520000)
            run(ref, "--audit", image, *args)
            run(ref, "--audit-stripped", without_sections(raw), *args)
            if i:
                external += 1
            else:
                run(ref, "--check", image, *args)
    # The middle member is largest. Both the next LMA and the following
    # VMA depend on full sizes, including inherited and member-local fills.
    third = assemble("overlay-3", SOURCE + """
        .section .mini,"a",@progbits
        .byte 0xcd
    """)
    script.write_text(TABLE.replace("*(.fast) }", "*(.fast) . = . + 3; } =0x0162")
                      .replace("  }\n", """    .mini { KEEP(*(.mini)) . = . + 3; LONG(LOADADDR(.slow)) }
  } =0xcafeba
""").replace("*(.last)", "KEEP(*(.last))"))
    args = ["--gc-sections", "-T", script, third]
    for i, tool in enumerate([[ref], *gnu]):
        image = Path(f"overlay-3-{i}")
        run(*tool, "-o", image, *args)
        raw = image.read_bytes()
        require(symbols(image)["after"][0] == 0x420010, "overlay peak lost on last member")
        for name, expected in [(".fast", "b821000000c3016201"), (".mini", "cdcafeba09005200")]:
            [h] = named_sections(raw, name)
            addr, pos, n = struct.unpack_from("<3Q", raw, h+16)
            require(addr == 0x420000 and raw[pos:pos+n] == bytes.fromhex(expected), (name, "wrong fill"))
            if not i:
                damaged = bytearray(raw)
                damaged[pos + (6 if name == ".fast" else 1)] ^= 1
                stripped = without_sections(damaged)
                run(ref, "--audit-stripped", stripped, *args, failure="")
                fixed = Path("fixed-" + name)
                run(ref, "--repair", stripped, "-o", fixed, *args)
                require(fixed.read_bytes() == raw, "damaged overlay fill")
                changes += 1
        run(ref, "--audit", image, *args)
        run(ref, "--audit-stripped", without_sections(raw), *args)
        external += int(i != 0)
    base = Path("overlay-rom-2-0")
    raw, storage = inspect_overlay(base, markers=True)
    args = ["-T", script, markers]
    script.write_text(TABLE)
    for name, (ph, pos, sh) in storage.items():
        for x in (ph+4, ph+8, ph+16, ph+24, ph+32, ph+40, ph+48, pos+1, sh+16, sh+24):
            bad = bytearray(raw)
            bad[x] ^= 1
            damaged = Path("bad-overlay")
            damaged.write_bytes(bad)
            run(ref, "--check", damaged, *args, failure="overlay layout")
            run(ref, "--audit", damaged, *args, failure="")
            run(ref, "--audit-stripped", without_sections(bad), *args,
                failure=None if x in (sh+16, sh+24) else "")
            fixed = Path(f"fixed-overlay-{changes}")
            run(ref, "--repair", damaged, "-o", fixed, *args)
            require(fixed.read_bytes() == raw, (name, "repair mismatch", x))
            changes += 1
    swap = (TABLE.replace(".fast", ".tmp").replace(".slow", ".fast").replace(".tmp", ".slow"))
    script.write_text(swap)
    clean, repaired = Path("swapped-overlay"), Path("moved-overlay")
    args = ["-T", script, obj]
    run(ref, "-o", clean, *args)
    run(ref, "--repair", "overlay-rom-0-0", "-o", repaired, *args)
    inspect_overlay(repaired, ".slow")
    require(repaired.read_bytes() == clean.read_bytes() != Path("overlay-rom-0-0").read_bytes(), "overlay edit")
    # A section symbol, a SIZE relocation and a NONE marker also create
    # a cross reference. NONE writes no bytes, so reject an image made
    # without the restriction even when its payload is unchanged.
    for kind, instruction in [
        ("global", "mov $bfunc,%eax"),
        ("local", "mov $local_b,%eax"),
        ("size", "mov $bfunc@SIZE,%eax"),
        ("marker", "mov $33,%eax; .reloc .-4, R_X86_64_NONE, bfunc"),
    ]:
        src = SOURCE.replace("mov $33,%eax", instruction).replace("bfunc:", "local_b: bfunc:")
        cross = assemble(f"cross-{kind}", src)
        image = Path(f"cross-allowed-{kind}")
        script.write_text(TABLE.replace("NOCROSSREFS", ""))
        run(ref, "-o", image, "-T", script, cross)
        run(ref, "--audit", image, "-T", script, cross)
        script.write_text(TABLE)
        run(ref, "-o", f"cross-{kind}", "-T", script, cross, failure="cross references")
        run(*gnu[0], "-o", f"cross-gnu-{kind}", "-T", script, cross, failure="cross reference")
        run(ref, "--audit", image, "-T", script, cross, failure="cross references")
        run(ref, "--audit-stripped", without_sections(image.read_bytes()), "-T", script, cross,
            failure="cross references")
    self_ref = assemble("self-overlay", SOURCE.replace(
        "mov $33,%eax", "mov $33,%eax; .reloc .-4, R_X86_64_NONE, afunc"))
    for i, tool in enumerate([[ref], gnu[0]]):
        image = Path(f"self-overlay-{i}")
        run(*tool, "-o", image, "-T", script, self_ref)
        run(ref, "--audit", image, "-T", script, self_ref)
        run(ref, "--audit-stripped", without_sections(image.read_bytes()), "-T", script, self_ref)
        external += int(i != 0)
    # Both symbols have the same numerical address. Ownership of the
    # script assignment determines which reference NOCROSSREFS permits.
    assigned = assemble("assigned-overlay", SOURCE.replace("mov $33,%eax", "mov $marked,%eax"))
    for name in (".slow", ".fast"):
        script.write_text(TABLE.replace(name + " {", name + " { marked = .;"))
        for i, tool in enumerate([[ref], gnu[0]]):
            image = Path(f"assigned-overlay-{name}-{i}")
            if name == ".slow":
                run(*tool, "-o", image, "-T", script, assigned, failure="cross reference")
            else:
                run(*tool, "-o", image, "-T", script, assigned)
                run(ref, "--audit", image, "-T", script, assigned)
                run(ref, "--audit-stripped", without_sections(image.read_bytes()), "-T", script, assigned)
                external += int(i != 0)
    for bad in (BANKS.replace("LENGTH = 16", "LENGTH = 15"), BANKS.replace("LENGTH = 22", "LENGTH = 21"),
                TABLE.replace("0x520000", "0x410000"), TABLE.replace("0x430000", "0x420004"),
                TABLE.replace("*(.fast)", "*(.absent)"), TABLE.replace(".slow {", ".fast {")):
        script.write_text(bad)
        run(ref, "-o", "invalid-overlay", *args, failure="")
    switches, damage = check_switch(ref, gnu, TABLE)
    shared, corruptions = check_banks(ref, gnu, SOURCE, BANKS)
    return external + switches + shared, changes + damage + corruptions
