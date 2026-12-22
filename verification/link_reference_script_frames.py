"""Verify scripted placement of a compact frame stream and its binary search index."""

from pathlib import Path
import struct

from link_reference import assemble, at, execute, named_sections, require, run, symbols
from link_reference_frame_audit import audit, without_sections
from link_reference_tls import START, inspect
from link_reference_unwind import checked


SCRIPT = """
SECTIONS {
  . = 0x410000 + SIZEOF_HEADERS;
  .boot : { *(.text) }
  .functions : { *(.text.live) *(.text.*) }
  .eh_frame_hdr 0x420000 : { *(.eh_frame_hdr) }
  .eh_frame 0x424008 : { KEEP(*(.eh_frame)) }
}
"""


def verify(path, names, reserved=0, physical=0x420000, alignment=4, base=0x410000):
    """GNU ld can trim FDE padding. Check each pointer independent of record sizes."""
    data = path.read_bytes()
    [frame] = named_sections(data, ".eh_frame")
    [header] = named_sections(data, ".eh_frame_hdr")
    va, off, size = struct.unpack_from("<QQQ", data, frame+16)
    addr, pos, length = struct.unpack_from("<QQQ", data, header+16)
    n, = struct.unpack_from("<H", data, 56)
    entry, = struct.unpack_from("<Q", data, 24)
    require(entry == base+64+56*(n+reserved), (path, "incorrect SIZEOF_HEADERS"))
    require((va, addr) == (0x424008, 0x420000), (path, "scripted frame placement"))
    require(at(data, va) == off and at(data, addr) == pos, (path, "unmapped frames"))
    [ph] = [h for h in struct.iter_unpack("<II6Q", data[64:64+56*n]) if h[0] == 0x6474e550]
    require(ph[1:] == (4, pos, addr, physical, length, length, alignment), (path, ph))
    tags, back, count = struct.unpack_from("<IiI", data, pos)
    require((tags, addr+4+back, count) == (0x3b031b01, va, len(names)), (path, "header"))
    table = symbols(path)
    for i, name in enumerate(names):
        pc, ptr = struct.unpack_from("<ii", data, pos+12+i*8)
        target = addr+ptr
        require(va <= target < va+size, (path, "outside frame stream", name))
        delta, = struct.unpack_from("<i", data, at(data, target+8))
        require(target+8+delta == addr+pc == table[name][0], (path, "wrong sorted FDE", name))


def check_measured(ref, bald, script):
    # The GNU stream can be shorter than the other two. The generated
    # words must be based on the actual stream, even with no sections.
    marker = assemble("marker", """
        .section .data.meta,"aw",@progbits
        .globl marker
        marker: .long 30
    """)
    script.write_text(SCRIPT.replace("\n}", """
        .tail 0x430000 : {
          KEEP(*(.data.meta)) LONG(SIZEOF(.eh_frame))
          QUAD(ADDR(.eh_frame) + SIZEOF(.eh_frame))
        }
        }"""))
    args = ["--eh-frame-hdr", "--gc-sections", "-e", "_start", "-T", script, "start.o", "frames.a", marker]
    for i, linker in enumerate([[ref], ["ld.bfd", "-static"]] + ([[bald, "--flavor", "ld.bfd", "-static"]] if bald else [])):
        out = Path(f"measured-{i}")
        run(*linker, "-o", out, *args)
        execute(out, 42)
        audit(ref, out, args)
        data = out.read_bytes()
        [frame] = named_sections(data, ".eh_frame")
        va, _, size = struct.unpack_from("<QQQ", data, frame+16)
        offset = at(data, 0x430000)
        require(struct.unpack_from("<IIQ", data, offset) == (30, size, va+size), (out, "stale frame extent"))
        bad = bytearray(without_sections(data))
        bad[offset+4] ^= 8
        Path("stale").write_bytes(bad)
        run(ref, "--audit-stripped", "stale", *args, failure="uncaught exception")


def header_page(ref, out, args):
    data = out.read_bytes()
    n, = struct.unpack_from("<H", data, 56)
    [pos] = [p for p in range(64, 64+56*n, 56) if struct.unpack_from("<IIQ", data, p) == (1, 4, 0)]
    # The second mmap covers the header page. Reject a writable prefix,
    # a zero-fill tail and a truncated header table, even with all code intact.
    for off, fmt, values in [(4, "I", (6,)), (32, "Q", (63+56*n,)), (32, "QQ", (63+56*n,)*2)]:
        bad = bytearray(without_sections(data))
        struct.pack_into("<"+fmt, bad, pos+off, *values)
        Path("shared-page").write_bytes(bad)
        run(ref, "--audit-stripped", "shared-page", *args, failure="uncaught exception")


def check_script_frames(ref, bald):
    script = Path("frames.ld")
    script.write_text(SCRIPT)
    for gc in (True, False):
        flags = ["--gc-sections"] if gc else []
        # No explicit runtime flag for GNU PROGBITS input in an archive.
        args = [*flags, "-e", "_start", "-T", script, "start.o", "frames.a"]
        names = ["live", "sibling"] + ([] if gc else ["dead"])
        image = Path(f"placed-{gc}")
        checked(ref, image, args, names)
        execute(image, 42)
        verify(image, names)
        audit(ref, image, args)
        data = image.read_bytes()
        require(at(data, 0x424008) - at(data, 0x420000) == 0x1008, "address gap consumed file space")
        for i, linker in enumerate([["ld.bfd"]] + ([[bald], [bald, "--flavor", "ld.bfd"]] if bald else [])):
            other = Path(f"other-{gc}-{i}")
            run(*linker, "-static", "--eh-frame-hdr", "-o", other, *args)
            execute(other, 42)
            # LLD and Bald's default emulation reserve one more program
            # header before dropping the empty writable load without GC.
            reserved = i == 1 and not gc
            verify(other, names, reserved=int(reserved))
            if reserved:
                run(ref, "--audit", other, *args, failure="uncaught exception")
            else:
                audit(ref, other, args)
            if gc and i == 0:
                header_page(ref, other, args)

    # All targets and CFA programs still match. Changing only the
    # script's requested frame or index address must invalidate the link.
    for old, new in [("0x424008", "0x425008"), ("0x420000", "0x421000")]:
        script.write_text(SCRIPT.replace(old, new))
        for mode in ["--audit", "--audit-stripped"]:
            run(ref, mode, image, *args, failure="wrong runtime script placement")
    script.write_text(SCRIPT.replace("0x420000 :", "0x420000 : AT(0x520000)"))
    moved = Path("relocated-index")
    run(ref, "-o", moved, *args)
    run(ref, "--check", moved, *args)
    execute(moved, 42)
    verify(moved, names, physical=0x520000)
    audit(ref, moved, args)
    wrong = bytearray(without_sections(moved.read_bytes()))
    count, = struct.unpack_from("<H", wrong, 56)
    [pos] = [p for p in range(64, 64+56*count, 56)
             if struct.unpack_from("<I", wrong, p)[0] == 0x6474e550]
    wrong[pos+24] ^= 4
    Path("wrong-index-address").write_bytes(wrong)
    run(ref, "--audit-stripped", "wrong-index-address", *args, failure="wrong runtime script placement")
    script.write_text(SCRIPT.replace("0x420000 :", "0x420000 : ALIGN(64)"))
    for i, linker in enumerate([[ref], ["ld.bfd", "-static", "--eh-frame-hdr"]] +
                               ([[bald, "--flavor", "ld.bfd", "-static", "--eh-frame-hdr"]] if bald else [])):
        aligned = Path(f"index-align-{i}")
        run(*linker, "-o", aligned, *args)
        execute(aligned, 42)
        verify(aligned, names, alignment=64)
        audit(ref, aligned, args)
        if not i:
            run(ref, "--check", aligned, *args)
            wrong = bytearray(without_sections(aligned.read_bytes()))
            count, = struct.unpack_from("<H", wrong, 56)
            [offset] = [p for p in range(64, 64+56*count, 56)
                        if struct.unpack_from("<I", wrong, p)[0] == 0x6474e550]
            struct.pack_into("<Q", wrong, offset+48, 4)
            Path("wrong-index-alignment").write_bytes(wrong)
            run(ref, "--audit-stripped", "wrong-index-alignment", *args, failure="wrong runtime script placement")
    check_measured(ref, bald, script)

    # Selecting only the records leaves the linker-generated index
    # as a read-only orphan. Its start follows the compact terminator.
    script.write_text(SCRIPT.replace(".eh_frame_hdr 0x420000 : { *(.eh_frame_hdr) }", ""))
    orphan = Path("implicit-index")
    checked(ref, orphan, ["--gc-sections", *args], ["live", "sibling"])
    audit(ref, orphan, ["--gc-sections", *args])
    data = orphan.read_bytes()
    [records] = named_sections(data, ".eh_frame")
    [header] = named_sections(data, ".eh_frame_hdr")
    addr, _, size = struct.unpack_from("<QQQ", data, records+16)
    require(struct.unpack_from("<Q", data, header+16)[0] == addr+size, "wrong orphan index")

    for source, reason in [
        (SCRIPT.replace("0x424008", "0x90000000"), "unwind displacement out of range"),
        (SCRIPT.replace(".eh_frame_hdr 0x", ".renamed 0x"), "unpadded"),
        (SCRIPT.replace("*(.eh_frame_hdr)", "*(.eh_frame_hdr) . = . + 4;"), "unpadded"),
    ]:
        script.write_text(source)
        run(ref, "-o", "bad-frames", *args, failure=reason)
        run(ref, "--audit", image, *args, failure="uncaught exception")
        require(not Path("bad-frames").exists(), "published invalid frame mapping")

    start = assemble("tls-start", START)
    obj = assemble("tls-frame", """
        .text
        .globl test
        test:
          .cfi_startproc
          mov %fs:x@tpoff,%eax
          incl %fs:x@tpoff
          ret
          .cfi_endproc
        .section .tdata,"awT",@progbits
        .balign 4
        .globl x
        .type x,@tls_object
        x: .long 42
        .size x,4
    """)
    script.write_text(SCRIPT.replace("KEEP(*(.eh_frame))", "stream = .; KEEP(*(.eh_frame))").replace(
        "\n}", """
        .meta 0x430000 : { QUAD(stream) LONG(SIZEOF_HEADERS) }
        .tdata : { *(.tdata) }
        .bss : { *(.bss) }
        }"""))
    image = Path("combined")
    inputs = ["--gc-sections", "-T", script, start, obj]
    checked(ref, image, inputs, ["test"])
    audit(ref, image, inputs)
    execute(image, 42)
    verify(image, ["test"])
    data = image.read_bytes()
    inspect(data, {"x": (42, 4)}, reference=False)
    ptr, size = struct.unpack_from("<QI", data, at(data, 0x430000))
    require(ptr == 0x424008 and size == 64+56*struct.unpack_from("<H", data, 56)[0],
            "script values omitted runtime metadata")


def check_script_languages(ref, args):
    script = Path("languages.ld")
    # The host maps these LOADs with one constant address/file delta.
    script.write_text("""
    SECTIONS {
      .text 0x401000 : { *(.text*) }
      .eh_frame_hdr 0x402000 : { *(.eh_frame_hdr) }
      .eh_frame 0x402080 : { KEEP(*(.eh_frame)) }
    }
    """)
    image = Path("placed-languages")
    inputs = ["-T", script, *args]
    checked(ref, image, inputs, ["cpp_step", "rust_step"])
    audit(ref, image, inputs)
    run("./host", image)
