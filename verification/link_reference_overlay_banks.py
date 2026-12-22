"""Two overlay windows can share a PT_LOAD at their common boundary."""

from pathlib import Path
import struct

from link_reference_phdr import without_sections
from link_reference_tools import assemble, named_sections, require, run, symbols


def check_banks(ref, gnu, source, banks):
    obj = assemble("double-window", source + """
        .section .third,"a",@progbits
        .quad __load_start_twolow, __load_stop_fourth
        .byte 7
        .section .fourth,"a",@progbits
        .byte 1,2,3,4,5,6
    """)
    # The second window uses the largest end in RAM and the *sum*
    # of the preceding members in ROM. Both banks are exact fits.
    second = """
        OVERLAY : NOCROSSREFS {
          .two-low { *(.third) }
          .fourth { *(.fourth) }
        } >RAM AT>ROM
        following = .;
    """
    layout = (banks.replace("LENGTH = 16", "LENGTH = 33").replace("LENGTH = 22", "LENGTH = 45")
              .replace("  .last ", second + "  .last "))
    script = Path("two-windows.ld")
    script.write_text(layout)
    args = ["-T", script, obj]
    clean = Path("two-windows")
    external = Path("two-windows-gnu")
    for image, tool in [(clean, [ref]), (external, gnu[0])]:
        run(*tool, "-o", image, *args)
        raw, names = image.read_bytes(), symbols(image)
        require((names["after"][0], names["following"][0]) == (0x420010, 0x420021),
                "incorrect overlay bank cursor")
        [row] = named_sections(raw, ".two-low")
        v, off, size = struct.unpack_from("<3Q", raw, row+16)
        require((v, size) == (0x420010, 17) and
                struct.unpack_from("<QQB", raw, off) == (0x520016, 0x52002d, 7),
                "wrong shared member or load symbols")
        run(ref, "--audit", image, *args)
        run(ref, "--audit-stripped", without_sections(raw), *args)
    # GNU joins .slow and .two-low. The second window's other
    # member runs at the same VMA but has a different copy source.
    start, = struct.unpack_from("<Q", raw, 32)
    count, = struct.unpack_from("<H", raw, 56)
    rows = range(start, start+56*count, 56)
    [ph] = [p for p in rows if struct.unpack_from("<Q", raw, p+24)[0] == 0x520006]
    require(struct.unpack_from("<II6Q", raw, ph) ==
            (1, 5, off-16, 0x420000, 0x520006, 33, 33, 4096), "missing shared load")
    [stack] = [p for p in rows if struct.unpack_from("<I", raw, p)[0] == 0x6474e551]
    changes = 0
    for pos in (ph+4, ph+8, ph+16, ph+24, ph+32, ph+40, ph+48, off+16, stack):
        bad = bytearray(raw)
        if pos == stack:
            bad[stack:stack+56] = raw[ph:ph+56]
        else:
            bad[pos] ^= 2 if pos == ph+4 else 1
        edited = Path("bad-shared")
        edited.write_bytes(bad)
        run(ref, "--audit", edited, *args, failure="")
        bare = without_sections(bad)
        run(ref, "--audit-stripped", bare, *args, failure="")
        fixed = Path(f"recovered-banks-{changes}")
        run(ref, "--repair", bare, "-o", fixed, *args)
        require(fixed.read_bytes() == clean.read_bytes(), "shared overlay repair")
        changes += 1
    for field in (33, 45):
        script.write_text(layout.replace(f"LENGTH = {field}", f"LENGTH = {field-1}"))
        run(ref, "-o", "overflow", *args, failure="")
    return 1, changes
