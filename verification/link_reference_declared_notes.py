"""Read-only note views of scripted loads, including merged GNU properties."""

from pathlib import Path
import shutil
import struct

from link_reference_notes import ABI, CET, ENTRY, EXTRA, WIDGET, inspect as inspect_note
from link_reference_phdr import without_sections
from link_reference_properties import FEATURE, annotated, inspect as inspect_property, program_rows
from link_reference_tools import assemble, execute, named_sections, require, run, symbols

PROPERTY = 0x6474e553

TABLE = """
PHDRS {
  code PT_LOAD FLAGS(5);
  meta PT_LOAD FLAGS(4);
  notes PT_NOTE FLAGS(4);
  pn PT_NOTE FLAGS(4);
  prop PT_GNU_PROPERTY FLAGS(4);
}
SECTIONS {
  .text 0x410000 : { *(.text) } :code
  .note.ABI-tag 0x420000 : { KEEP(*(.note.ABI-tag)) } :meta :notes
  .note.widget : { KEEP(*(.note.widget)) } :meta :notes
  .note.gnu.property : { KEEP(*(.note.gnu.property)) } :meta :pn :prop
}
"""


def contents(obj, name):
    data = Path(obj).read_bytes()
    [sh] = named_sections(data, name)
    off, size = struct.unpack_from("<QQ", data, sh+24)
    return data[off:off+size]


def note_addresses(ref, script, args, gnu, linkers):
    # A segment AT changes the load's physical base but leaves the
    # section expressions alone. A section AT moves every alias.
    segment = TABLE.replace("meta PT_LOAD", "meta PT_LOAD AT(0x620000)")
    section = TABLE.replace("0x420000 :", "0x420000 : AT(0x620000)").replace(
        ".note.widget :", ".note.widget : AT(LOADADDR(.note.ABI-tag) + SIZEOF(.note.ABI-tag))")
    family = [[ref], *linkers]
    if lld := shutil.which("ld.lld"):
        family.append([lld, "-static", "-e", "_start", "--build-id=none"])
    external = changes = 0
    for i, src in enumerate([segment, section]):
        request = src.replace("PT_GNU_PROPERTY", "0x6474e553")
        request = request.rstrip()[:-1] + """
          last_word = ADDR(.note.ABI-tag) + SIZEOF(.note.ABI-tag)-ALIGNOF(.note.ABI-tag);
        }"""
        script.write_text(request)
        for j, tool in enumerate(family):
            path = Path(f"declared-lma-{i}-{j}")
            run(*tool, "-o", path, *args)
            data = path.read_bytes()
            execute(path, 42)
            inspect_property(path, [(FEATURE, 1)])
            [_, meta] = program_rows(data, 1)
            notes, view = program_rows(data, 4)
            [prop] = program_rows(data, PROPERTY)
            require(struct.unpack_from("<QQ", data, meta+16) == (0x420000, 0x620000),
                    "wrong note load")
            require(symbols(path)["last_word"][0] == 0x420000 + len(contents(path, ".note.ABI-tag")) - 4,
                    "hyphenated section query or subtraction")
            delta = 0x200000 if i or tool in gnu else 0
            for pos in (notes, view, prop):
                vma, lma = struct.unpack_from("<QQ", data, pos+16)
                require(lma == vma + delta, (tool, "wrong note address", vma, lma))
            run(ref, "--audit", path, *args)
            run(ref, "--audit-stripped", without_sections(data), *args)
            if j:
                external += 1
                continue
            # Toggling both property rows preserves their agreement,
            # but leaves the ordinary note in the other convention.
            for n, positions in enumerate([(notes,), (view, prop), (notes, view, prop)]):
                bad = bytearray(data)
                shift = -delta if i else (0x210000 if len(positions) == 3 else 0x200000)
                for pos in positions:
                    old, = struct.unpack_from("<Q", data, pos+24)
                    struct.pack_into("<Q", bad, pos+24, old+shift)
                damaged = Path("mixed-note-address")
                damaged.write_bytes(bad)
                run(ref, "--audit", damaged, *args, failure="program header mismatch")
                run(ref, "--audit-stripped", without_sections(bad), *args,
                    failure="program header mismatch")
                fixed = Path(f"fixed-note-lma-{i}-{n}")
                run(ref, "--repair", damaged, "-o", fixed, *args)
                require(fixed.read_bytes() == data, "stale note load address")
                changes += 1
    return external, changes


def check_declared_notes(ref, gnu, linkers):
    script = Path("declared-notes.ld")
    one = assemble("first-note", ENTRY + ABI + WIDGET + CET)
    two = annotated("other-note", EXTRA, [(FEATURE, 1)])
    abi = contents(one, ".note.ABI-tag")
    widgets = contents(one, ".note.widget") + contents(two, ".note.widget")
    ordinary = assemble("ordinary-notes", ENTRY + ABI + WIDGET)
    simple = """
      PHDRS { code PT_LOAD FLAGS(5); meta PT_LOAD FLAGS(4); notes PT_NOTE FLAGS(4); }
      SECTIONS {
        .text 0x410000 : { *(.text) } :code
        .note.bundle 0x420000 : { *(.note.*) } :meta :notes
      }
    """
    args = ["-T", script, one, two]
    external, changes = note_addresses(ref, script, args, gnu, linkers)
    script.write_text(simple)
    for i, tool in enumerate([[ref], *gnu]):
        image = Path(f"named-notes-{i}")
        run(*tool, "-o", image, "-T", script, ordinary)
        execute(image, 42)
        data = image.read_bytes()
        inspect_note(data, ".note.bundle", abi + contents(one, ".note.widget"))
        run(ref, "--audit", image, "-T", script, ordinary)
        run(ref, "--audit-stripped", without_sections(data), "-T", script, ordinary)
        external += int(i != 0)
    implicit = TABLE.replace("PT_NOTE FLAGS(4)", "PT_NOTE").replace(
        "PT_GNU_PROPERTY FLAGS(4)", "PT_GNU_PROPERTY")
    for n, src in enumerate([TABLE, TABLE.replace("PT_GNU_PROPERTY", "0x6474e553"), implicit,
                             TABLE.replace("PT_NOTE", "0x4")]):
        script.write_text(src)
        current = ["--gc-sections", *args] if n == 2 else args
        family = [[ref], *gnu]
        if n == 1 and (lld := shutil.which("ld.lld")):
            family.append([lld, "-static", "-e", "_start", "--build-id=none"])
        for i, tool in enumerate(family):
            image = Path(f"declared-notes-{n}-{i}")
            run(*tool, "-o", image, *current)
            execute(image, 42)
            raw = image.read_bytes()
            notes, _, _ = inspect_note(raw, ".note.ABI-tag", abi)
            same, _, _ = inspect_note(raw, ".note.widget", widgets)
            require(notes == same and len(program_rows(raw, 4)) == 2, "separate ordinary note views")
            inspect_property(image, [(FEATURE, 1)])
            run(ref, "--audit", image, *current)
            run(ref, "--audit-stripped", without_sections(raw), *current)
            if i:
                external += 1
            else:
                run(ref, "--check", image, *current)
    script.write_text(TABLE)
    base = Path("declared-notes-0-0")
    raw = base.read_bytes()
    [prop] = program_rows(raw, PROPERTY)
    [notes, view] = program_rows(raw, 4)
    [sh] = named_sections(raw, ".note.gnu.property")
    _, _, start = inspect_note(raw, ".note.widget", widgets)
    off, = struct.unpack_from("<Q", raw, prop+8)
    for position in [notes, notes+4, notes+24, notes+32, view+8, view+16, view+48,
                     prop+4, prop+8, prop+16, prop+24, prop+32, prop+40, prop+48, start+16, off+24]:
        bad = bytearray(raw)
        bad[position] ^= 1
        damaged = Path("bad-declared-note")
        damaged.write_bytes(bad)
        run(ref, "--check", damaged, *args, failure="declared layout")
        run(ref, "--audit", damaged, *args, failure="")
        run(ref, "--audit-stripped", without_sections(bad), *args, failure="")
        restored = Path(f"repaired-note-{position}")
        run(ref, "--repair", damaged, "-o", restored, *args)
        require(restored.read_bytes() == raw, ("declared note repair", position))
        changes += 1
    for position in (sh+4, sh+24, sh+48):
        bad = bytearray(raw)
        bad[position] ^= 1
        Path("bad-note-directory").write_bytes(bad)
        run(ref, "--audit", "bad-note-directory", *args, failure="")
        run(ref, "--audit-stripped", "bad-note-directory", *args)
        changes += 1
    # The contributing objects have feature masks 3 and 1. An edit to
    # the second input changes the intersection and no section sizes.
    edited = annotated("edited-note", EXTRA, [(FEATURE, 2)])
    updated = ["-T", script, one, edited]
    clean, fixed = Path("clean-note"), Path("fixed-note")
    run(ref, "-o", clean, *updated)
    run(ref, "--repair", base, "-o", fixed, *updated)
    require(clean.read_bytes() == fixed.read_bytes() != raw, "unchanged property after edit")
    inspect_property(fixed, [(FEATURE, 2)])
    execute(fixed, 42)
    for bad in [TABLE.replace("PT_NOTE FLAGS(4)", "PT_NOTE FLAGS(6)", 1),
                TABLE.replace(" :pn :prop", " :prop"),
                TABLE.replace(" :pn :prop", " :pn"),
                TABLE.replace(" :pn :prop", " :notes :prop"),
                TABLE.replace(" :code", " :code :notes"),
                TABLE.replace(" :meta :notes", " :meta"),
                TABLE.replace(".note.widget :", ".note.widget 0x421000 :")]:
        script.write_text(bad)
        run(ref, "-o", "bad-note-headers", *args, failure="")
    return external, changes
