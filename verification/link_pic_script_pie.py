"""Scripted static PIE, including generated tables and relocation startup."""

from pathlib import Path
import shutil
import struct

from link_pic_strip import check_stripping
from link_reference_tools import assemble, at, execute, named_sections, require, run, symbols


SOURCE = """
    .globl _start, item, ptr
    .text
    _start:
        mov item@GOTPCREL(%rip),%rcx
        mov ptr(%rip),%rax
        mov (%rcx),%edi
        add (%rax),%edi
        mov $60,%eax
        syscall
    .data
    .balign 8
    item: .long 21
    .balign 8
    ptr: .quad item
"""

LAYOUT = """
SECTIONS {
  .text 0x410000 : { *(.text) }
  .pic.start : { *(.pic.start) }
  .dynstr 0x420000 : { *(.dynstr) }
  .dynsym : { *(.dynsym) }
  .hash : { *(.hash) }
  .gnu.hash : { *(.gnu.hash) }
  .rela.dyn : { *(.rela.dyn) }
  .relr.dyn : { *(.relr.dyn) }
  .data 0x430000 : { *(.data) . = . + 5; } =0xfecafeca
  .got 0x440000 : { *(.got) }
  .got.plt : { *(.got.plt) }
  .dynamic : { *(.dynamic) }
}
"""

REPORT = """
  hdr = SIZEOF_HEADERS;
  .report : {
    QUAD(SIZEOF_HEADERS)
    QUAD(ADDR(.dynamic))
    QUAD(SIZEOF(.dynamic))
    QUAD(SIZEOF(.dynsym))
    QUAD(SIZEOF(.pic.start))
    QUAD(LOADADDR(.dynamic))
  }
"""


def verify(ref, args, image, raw, without_tables, reject=False):
    stripped = Path("pie-no-sections")
    stripped.write_bytes(without_tables(raw))
    reason = "" if reject else None
    run(ref, "--audit", image, *args, failure=reason)
    run(ref, "--audit-stripped", stripped, *args, failure=reason)


def dynamic_views(raw, requested):
    start, = struct.unpack_from("<Q", raw, 32)
    n, = struct.unpack_from("<H", raw, 56)
    rows = range(start, start + n * 56, 56)
    [view] = [p for p in rows if struct.unpack_from("<I", raw, p)[0] == 2]
    pos, vma, lma, size = struct.unpack_from("<4Q", raw, view+8)
    if requested is not None:
        require((vma, lma) == (0x450000, requested), "wrong PT_DYNAMIC load address")
    for p in rows:
        if struct.unpack_from("<I", raw, p)[0] != 1:
            continue
        file, v, load, count = struct.unpack_from("<4Q", raw, p+8)
        if v <= vma and vma + size <= v + count:
            require(vma-v == pos-file == lma-load, "inconsistent PT_DYNAMIC and PT_LOAD")
            return view, p, lma
    raise AssertionError("unmapped .dynamic")


def permuted_slots(ref, command, common, image, without_tables, section):
    # The two load displacements end at offsets 7 and 14. Exchange
    # both slots and adjust the uses. RELR describes the same addresses,
    # and the script constrains the range without fixing the key order.
    obj = assemble("pie-two-slots", SOURCE.replace("mov ptr(%rip),%rax",
                   "mov ptr@GOTPCREL(%rip),%rdx\n        mov (%rdx),%rax"))
    flags = [*common[:-1], obj]
    args = ["-static-pie", *flags]
    run(*command, "--hash-style=both", "-o", image, *flags)
    raw = image.read_bytes()
    verify(ref, args, image, raw, without_tables)
    base, pos, size = section(raw, ".got")
    start = symbols(image)["_start"][0]
    require(size == 16, "expected two GOT slots")
    moved = bytearray(raw)
    first, second = struct.unpack_from("<QQ", raw, pos)
    require(first != second, "shared distinct targets")
    struct.pack_into("<QQ", moved, pos, second, first)
    for end in (7, 14):
        use = at(raw, start+end-4)
        delta, = struct.unpack_from("<i", raw, use)
        slot = start+end+delta
        require(slot in (base, base+8), "GOT use out of range")
        struct.pack_into("<i", moved, use, delta + (8 if slot == base else -8))
    image.write_bytes(moved)
    verify(ref, args, image, moved, without_tables)
    moved[pos:pos+8] = raw[pos:pos+8]
    image.write_bytes(moved)
    verify(ref, args, image, moved, without_tables, reject=True)


def verify_generated(ref, args, image, raw, without_tables, script, layout, split):
    # Leave every input and dynamic field intact and change a single
    # script request. Both audits must notice even after stripping.
    reloc = ".rela.dyn" if split else ".relr.dyn"
    for name, edit in [
        (".dynstr 0x420000 :", ".dynstr 0x421000 :"),
        (".dynstr 0x420000 :", ".dynstr 0x420000 : AT(0x520000)"),
        (".dynsym :", ".dynsym 0x421000 :"),
        (".hash :", ".hash 0x422000 :"),
        (".gnu.hash :", ".gnu.hash 0x423000 :"),
        (reloc + " :", reloc + " 0x424000 :"),
        (".got 0x440000 :", ".got 0x441000 :"),
        (".got 0x440000 :", ".got 0x440000 : AT(0x540000)"),
        (".got.plt :", ".got.plt 0x442000 :"),
    ]:
        require(layout.count("  " + name) == 1, ("missing generated selector", name))
        script.write_text(layout.replace("  " + name, "  " + edit))
        verify(ref, args, image, raw, without_tables, reject=True)
    script.write_text(layout)
    [plt] = named_sections(raw, ".got.plt")
    off, = struct.unpack_from("<Q", raw, plt+24)
    for pos in (off, off+8, off+16):
        bad = bytearray(raw)
        bad[pos] ^= 1
        image.write_bytes(bad)
        verify(ref, args, image, bad, without_tables, reject=True)
    image.write_bytes(raw)


def check_script_pie(ref, others, at_bias, section, without_tables):
    obj = assemble("pie-script", SOURCE)
    script = Path("script-pie.ld")
    external = changes = 0
    for pack in ("pack-relative-relocs", "nopack-relative-relocs"):
        split = pack == "nopack-relative-relocs"
        rom = 0x550000 if split else None
        layout = LAYOUT.replace(".dynamic :", ".dynamic 0x450000 : AT(0x550000)") if split else LAYOUT
        script.write_text(layout)
        common = ["--no-relax", "-z", pack, "-T", script, obj]
        opts = ["-static-pie", *common]
        linkers = list(others)
        if lld := shutil.which("ld.lld"):
            linkers.append(lld)
        for i, tool in enumerate(linkers):
            image = Path(f"external-pie-script-{i}")
            # The PIC audit checks the initial word as well as the
            # relocation. Ask LLD to materialize explicit addends too.
            flags = ["--apply-dynamic-relocs"] if tool == lld else []
            command = [tool, *flags, "-static", "-pie", "--no-dynamic-linker", "--build-id=none",
                       "-e", "_start", "-z", "norelro"]
            run(*command, "--hash-style=both", "-o", image, *common)
            raw = image.read_bytes()
            require(symbols(image)["item"][0] == 0x430000, "scripted external data")
            view, load, _ = dynamic_views(raw, rom)
            gap = at(raw, 0x430010)
            require(raw[gap:gap+5] == bytes.fromhex("fecafecafe"), "external fill")
            # GNU ld can produce ET_EXEC at a fixed virtual address.
            if struct.unpack_from("<H", raw, 16)[0] == 3:
                verify(ref, opts, image, raw, without_tables)
                verify_generated(ref, opts, image, raw, without_tables, script, layout, split)
                for pos in (gap, view+24, load+24):
                    bad = bytearray(raw)
                    bad[pos] ^= 1
                    image.write_bytes(bad)
                    verify(ref, opts, image, bad, without_tables, reject=True)
                if split:
                    # Matching headers can still violate an explicit AT.
                    bad = bytearray(raw)
                    bad[view+24] ^= 1
                    bad[load+24] ^= 1
                    image.write_bytes(bad)
                    verify(ref, opts, image, bad, without_tables, reject=True)
                    image.write_bytes(raw)
                    for before, after in [("0x450000", "0x451000"), ("0x550000", "0x551000")]:
                        script.write_text(layout.replace(before, after))
                        verify(ref, opts, image, raw, without_tables, reject=True)
                    script.write_text(layout)
                external += 1
                if not split:
                    permuted_slots(ref, command, common, Path(f"external-pie-slots-{i}"),
                                   without_tables, section)
                    external += 1
                    # LLD can retain an empty .got while Bald omits it.
                    # Check the adjacent tables with each hash format.
                    relaxed = ["--relax", *common[1:]]
                    for style in ("gnu", "sysv"):
                        other = Path(f"external-pie-empty-{i}-{style}")
                        run(*command, "--hash-style="+style, "-o", other, *relaxed)
                        data = other.read_bytes()
                        require(all(struct.unpack_from("<Q", data, sh+32)[0] == 0
                                    for sh in named_sections(data, ".got")), "unrelaxed GOT")
                        verify(ref, ["-static-pie", *relaxed], other, data, without_tables)
                        external += 1
        for flag in ("--no-relax", "--relax"):
            src = layout.replace("\n}", REPORT + "\n}")
            script.write_text(src)
            args = ["-static-pie", flag, "-z", pack, "-T", script, obj]
            image = Path(f"scripted-pie-{pack}-{flag}")
            run(ref, "-o", image, *args)
            run(ref, "--check", image, *args)
            execute(image, 42)
            check_stripping(image)
            raw = image.read_bytes()
            verify(ref, args, image, raw, without_tables)
            for bias in (-0x200000, 0, 0x40000000, 0x2000000000):
                at_bias(raw, bias)
            hdr = 64 + 56 * struct.unpack_from("<H", raw, 56)[0]
            stub, code, length = section(raw, ".pic.start")
            dyn, doff, size = section(raw, ".dynamic")
            view, load, lma = dynamic_views(raw, rom)
            _, report, n = section(raw, ".report")
            require(symbols(image)["hdr"][0] == hdr, "SIZEOF_HEADERS assignment")
            require(n == 48 and struct.unpack_from("<6Q", raw, report) == (hdr, dyn, size, 24, length, lma),
                    "script directives did not see the generated tables")
            require(struct.unpack_from("<Q", raw, 24)[0] == stub, "bootstrap entry")
            require(bool(list(named_sections(raw, ".got"))) == (flag == "--no-relax"), "GOT relaxation")
            table = ".relr.dyn" if pack == "pack-relative-relocs" else ".rela.dyn"
            _, rows, _ = section(raw, table)
            for pos in (24, 64+8, code, report, doff+8, rows, view+24, load+24,
                        at(raw, 0x430010), at(raw, 0x430008)):
                bad = bytearray(raw)
                bad[pos] ^= 1
                damaged, repaired = Path("damaged-pie"), Path(f"{image}-fixed-{pos}")
                damaged.write_bytes(bad)
                run(ref, "--check", damaged, *args, failure="does not satisfy")
                verify(ref, args, damaged, bad, without_tables, reject=True)
                run(ref, "--repair", damaged, "-o", repaired, *args)
                require(repaired.read_bytes() == raw, ("scripted PIE repair", pos))
                changes += 1
            script.write_text(src.replace("0x430000", "0x435000"))
            clean, repaired = Path(f"{image}-changed"), Path(f"{image}-moved")
            run(ref, "-o", clean, *args)
            run(ref, "--repair", image, "-o", repaired, *args)
            require(raw != repaired.read_bytes() == clean.read_bytes(), "PIE script edit")
            execute(repaired, 42)
            at_bias(repaired.read_bytes(), 0x2000000000)
    relative = assemble("pie-owner", SOURCE.replace("ptr: .quad item", "ptr: .quad data_start"))
    script.write_text(LAYOUT.replace("*(.data)", "data_start = .; *(.data)"))
    image = Path("owned-pie")
    run(ref, "-o", image, "-static-pie", "-T", script, relative)
    execute(image, 42)
    at_bias(image.read_bytes(), 0x40000000)
    # Resolving the owner must not relax away the slot that contributed
    # to a measured assignment. Both the pointer and the slot move.
    pair = assemble("pie-got-owner", SOURCE.replace("item@GOTPCREL", "data_start@GOTPCREL")
                    .replace("ptr: .quad item", "ptr: .quad data_start"))
    args = ["-static-pie", "--relax", "-T", script, pair]
    image = Path("owned-got-pie")
    run(ref, "-o", image, *args)
    raw = image.read_bytes()
    _, pos, n = section(raw, ".got")
    require(n == 8 and struct.unpack_from("<Q", raw, pos)[0] == 0x430000, "unstable assignment slot")
    verify(ref, args, image, raw, without_tables)
    execute(image, 42)
    at_bias(raw, 0x2000000000)

    # An odd address cannot be a direct RELR word. Keep the aligned
    # GOT in RELR and remeasure both tables after applying SUBALIGN.
    script.write_text(LAYOUT.replace(".data 0x430000 : { *(.data)",
                                     ".data 0x430000 : SUBALIGN(1) { BYTE(0x98) *(.data)"))
    image = Path("mixed-script-pie")
    args = ["-static-pie", "--no-relax", "-T", script, obj]
    run(ref, "-o", image, *args)
    raw = image.read_bytes()
    _, rela, n = section(raw, ".rela.dyn")
    _, relr, m = section(raw, ".relr.dyn")
    require(n == 24 and struct.unpack_from("<3Q", raw, rela) == (0x430009, 8, 0x430001),
            "wrong unaligned RELA word")
    require(m == 8 and struct.unpack_from("<Q", raw, relr)[0] == 0x440000, "wrong aligned RELR word")
    verify(ref, args, image, raw, without_tables)
    execute(image, 42)
    at_bias(raw, -0x200000)
    for invalid in (".different : { *(.dynamic) }", ".dynamic : { *(.dynamic) . = . + 8; }",
                    ".dynamic : { BYTE(1) *(.dynamic) }"):
        script.write_text(LAYOUT.replace(".dynamic : { *(.dynamic) }", invalid))
        run(ref, "-o", "invalid-pie", "-static-pie", "-T", script, obj, failure="")
    return external, changes
