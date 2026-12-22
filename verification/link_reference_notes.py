"""ELF ABI and application notes, with and without a section table."""

from pathlib import Path
import struct

from link_reference_properties import program_rows
from link_reference_sections import stripped
from link_reference_static import images
from link_reference_tools import assemble, at, named_sections, require, run


ENTRY = """
    .global _start
    _start: mov $42,%edi; mov $60,%eax; syscall
"""
ABI = """
    .section .note.ABI-tag,"a",@note
    .p2align 2
    .long 4,16,1
    .asciz "GNU"
    .long 0,3,2,0
"""
WIDGET = """
    .section .note.widget,"a",@note
    .p2align 2
    .long 4,4,125
    .asciz "BAL"
    .long 0x12345678
"""
EXTRA = """
    .section .note.widget,"a",@note
    .p2align 2
    .long 5,3,101
    .asciz "NAME"
    .p2align 2
    .byte 10,11,12
    .p2align 2
    .long 0,0,2
"""
CET = """
    .section .note.gnu.property,"a",@note
    .p2align 3
    .long 4,16,5
    .asciz "GNU"
    .long 0xc0000002,4,3,0
"""


def row(data, name):
    header, = named_sections(data, name)
    return header


def inspect(data, name, payload):
    header = row(data, name)
    kind, flags, addr, pos, size, link, info, align, entsize = struct.unpack_from("<I4QII2Q", data, header+4)
    require((kind, flags, size, link, info, align, entsize) == (7, 2, len(payload), 0, 0, 4, 0), name)
    require(at(data, addr) == pos and data[pos:pos+size] == payload, name)
    matches = []
    for ph in program_rows(data, 4):
        flags, off, start, _, length, mem, align = struct.unpack_from("<I6Q", data, ph+4)
        if off <= pos and pos+size <= off+length:
            require((flags, start+pos-off, length, align) == (4, addr, mem, 4), name)
            matches.append(ph)
    ph, = matches
    return ph, header, pos


def damaged_output(ref, path, inputs, ph, sh, pos):
    data = bytearray(path.read_bytes())
    bad = Path("note-broken")
    for field in [ph, ph+4, ph+8, ph+16, ph+32, ph+40, ph+48, pos, pos+4, pos+8, pos+16]:
        change = data.copy()
        change[field] ^= 1
        bad.write_bytes(change)
        for mode in ("--audit", "--audit-stripped"):
            run(ref, mode, bad, *inputs, failure="")
    for field in [sh+4, sh+8, sh+16, sh+24, sh+32, sh+40, sh+44, sh+48, sh+56]:
        change = data.copy()
        change[field] ^= 1
        bad.write_bytes(change)
        run(ref, "--audit", bad, *inputs, failure="")
        run(ref, "--audit-stripped", bad, *inputs)


def malformed(ref, entry, notes, partial):
    bad = Path("bad-input.o")
    for obj, label in [(notes, ".note.ABI-tag"), (partial, ".note.gnu.build-id")]:
        data = bytearray(Path(obj).read_bytes())
        sh = row(data, label)
        pos, = struct.unpack_from("<Q", data, sh+24)
        # Overruns, unterminated owner, truncated descriptor, wrong
        # alignment and a GNU property disguised as an ordinary note.
        for field, value in [(pos, 255), (pos+4, 255), (pos+15, 1), (sh+32, 19),
                             (sh+48, 8), (pos+8, 5), (sh+40, 1), (sh+44, 1)]:
            change = data.copy()
            change[field] = value
            bad.write_bytes(change)
            run(ref, "-o", "bad", *([entry] if obj == notes else []), bad, failure="")
    reloc = assemble("reloc-note", WIDGET.replace("0x12345678", "_start"))
    run(ref, "-o", "bad", entry, reloc, failure="")
    Path("notes.ld").write_text("SECTIONS { .text : { *(.text) } .note : { *(.note.*) } }")
    run(ref, "-T", "notes.ld", "-o", "bad", entry, notes, failure="")


def check_notes(ref, producers):
    entry = assemble("notes-start", ENTRY)
    notes = assemble("notes", ABI+WIDGET)
    extra = assemble("more", EXTRA)
    abi = struct.pack("<III4s4I", 4, 16, 1, b"GNU", 0, 3, 2, 0)
    widget = struct.pack("<III4sI", 4, 4, 125, b"BAL", 0x12345678)
    more = struct.pack("<III8s4sIII", 5, 3, 101, b"NAME", b"\x0a\x0b\x0c", 0, 0, 2)
    partial = "partial.o"
    run("ld.bfd", "-r", "--build-id=sha1", "-o", partial, entry, notes)
    run("ar", "rcs", "dormant.a", extra)
    combined = assemble("combined-notes", ENTRY+ABI+WIDGET+CET)
    for case, inputs, payload in [
        ("ordinary", [entry, notes, "dormant.a"], widget),
        ("coalesced", ["--gc-sections", entry, notes, extra], widget+more),
        ("partial", ["--gc-sections", partial, extra], widget+more),
        ("property", [combined], widget),
        ("runtime", ["--eh-frame-hdr", entry, notes], widget),
    ]:
        for tool, path in images(ref, producers, "notes-"+case, inputs, 42):
            data = bytearray(path.read_bytes())
            require(not list(named_sections(data, ".note.gnu.build-id")), "stale build ID")
            inspect(data, ".note.ABI-tag", abi)
            where = inspect(data, ".note.widget", payload)
            if case == "property":
                row(data, ".note.gnu.property")
            stripped(ref, path, inputs)
            data[40:48] = bytes(8)
            data[58:64] = bytes(6)
            Path("no-note-directory").write_bytes(data)
            run(ref, "--audit-stripped", "no-note-directory", *inputs)
            if tool == ref and case == "coalesced":
                damaged_output(ref, path, inputs, *where)
    malformed(ref, entry, notes, partial)
    print("Mapped ABI and application notes, build IDs and stripped note audits passed")
