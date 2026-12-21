"""Verify scripted placement of a compact frame stream and its binary search index."""

from pathlib import Path
import struct

from link_reference import assemble, at, execute, named_sections, require, run, symbols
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


def verify(path, names, reserved=0):
    """GNU ld can trim FDE padding. Check each pointer independent of record sizes."""
    data = path.read_bytes()
    [frame] = named_sections(data, ".eh_frame")
    [header] = named_sections(data, ".eh_frame_hdr")
    va, off, size = struct.unpack_from("<QQQ", data, frame+16)
    addr, pos, length = struct.unpack_from("<QQQ", data, header+16)
    n, = struct.unpack_from("<H", data, 56)
    entry, = struct.unpack_from("<Q", data, 24)
    require(entry == 0x410000+64+56*(n+reserved), (path, "incorrect SIZEOF_HEADERS"))
    require((va, addr) == (0x424008, 0x420000), (path, "scripted frame placement"))
    require(at(data, va) == off and at(data, addr) == pos, (path, "unmapped frames"))
    [ph] = [h for h in struct.iter_unpack("<II6Q", data[64:64+56*n]) if h[0] == 0x6474e550]
    require(ph[1:] == (4, pos, addr, addr, length, length, 4), (path, ph))
    tags, back, count = struct.unpack_from("<IiI", data, pos)
    require((tags, addr+4+back, count) == (0x3b031b01, va, len(names)), (path, "header"))
    table = symbols(path)
    for i, name in enumerate(names):
        pc, ptr = struct.unpack_from("<ii", data, pos+12+i*8)
        target = addr+ptr
        require(va <= target < va+size, (path, "outside frame stream", name))
        delta, = struct.unpack_from("<i", data, at(data, target+8))
        require(target+8+delta == addr+pc == table[name][0], (path, "wrong sorted FDE", name))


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
        data = image.read_bytes()
        require(at(data, 0x424008) - at(data, 0x420000) == 0x1008, "address gap consumed file space")
        for i, linker in enumerate([["ld.bfd"]] + ([[bald], [bald, "--flavor", "ld.bfd"]] if bald else [])):
            other = Path(f"other-{gc}-{i}")
            run(*linker, "-static", "--eh-frame-hdr", "-o", other, *args)
            execute(other, 42)
            # LLD and Bald's default emulation reserve one more program
            # header before dropping the empty writable load without GC.
            verify(other, names, reserved=int(i == 1 and not gc))

    # Selecting only the records leaves the linker-generated index
    # as a read-only orphan. Its start follows the compact terminator.
    script.write_text(SCRIPT.replace(".eh_frame_hdr 0x420000 : { *(.eh_frame_hdr) }", ""))
    orphan = Path("implicit-index")
    checked(ref, orphan, ["--gc-sections", *args], ["live", "sibling"])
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
    checked(ref, image, ["--gc-sections", "-T", script, start, obj], ["test"])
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
    checked(ref, image, ["-T", script, *args], ["cpp_step", "rust_step"])
    run("./host", image)
