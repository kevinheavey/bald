"""An FDE can lose an alignment word only between CFA instructions."""

from pathlib import Path
import struct

from link_arch_frames import frame_section
from link_arch_tools import assemble, reference
from link_reference_tools import named_sections, require, run


def extended_names(image):
    # Move the section name table beyond the 16-bit escape value.
    # The entry at 0xffff is a real section, not the string table.
    directory, = struct.unpack_from("<Q", image, 40)
    count, names = struct.unpack_from("<HH", image, 60)
    require(0 < names < count and directory + 64*count == len(image), "unexpected directory")
    offset = directory+64*names
    strings = image[offset:offset+64]
    empty = struct.pack("<II7Q", 0, 1, 0, 0, 0, 0, 0, 1, 0)
    result = bytearray(image)
    result[offset:offset+64] = empty
    result += empty*(0x10000-count) + strings
    struct.pack_into("<HH", result, 60, 0, 0xffff)
    struct.pack_into("<QI", result, directory+32, 0x10001, 0x10000)
    return result


def frame_padding(args):
    targets = run(args.clang, "--print-targets")
    for target, name, machine, code, scale, data_scale, ra, sp in [
        ("aarch64", "aarch64", 183, "nop\nret", 1, 124, 30, 31),
        ("riscv64", "riscv64", 243, ".option norvc\nnop\nret", 1, 120, 1, 2),
        ("powerpc64le", "ppc64le", 21, ".abiversion 2\nnop\nblr", 4, 120, 65, 1),
        ("loongarch64", "loongarch64", 258, "nop\njr $ra", 1, 120, 1, 3),
    ]:
        if name not in targets:
            continue
        pc = (".reloc ., R_RISCV_32_PCREL, .Lfirst\n.long 0" if machine == 243
              else ".long .Lfirst - .")
        for end in [0, 14]:
            # With DW_CFA_def_cfa_offset (14) in the final position,
            # the first zero of the alignment word is a ULEB operand.
            stem = f"cfa-{name}-{end}"
            obj = assemble(args.clang, target, stem, f"""
.text
.globl _start
_start:
.Lfirst:
{code}
.section .eh_frame,"a",%progbits
.balign 8
.long 16, 0
.byte 1, 122, 82, 0, {scale}, {data_scale}, {ra}, 1, 27, 12, {sp}, 0
.long 24, 24
{pc}
.long 8
.byte 0, 65, 14, 16, 0, 0, 0, {end}
.long 0
""")
            data, _ = reference(args.ref, stem, machine, [obj])
            _, pos, size = frame_section(data)
            [row] = named_sections(data, ".eh_frame")
            require(size == 52 and data[pos+43] == end, "unexpected CFA fixture")

            def audit(length, extent, *, bad=False, corrupt=False, extended=False):
                out = bytearray(data)
                struct.pack_into("<I", out, pos+20, length)
                struct.pack_into("<Q", out, row+32, extent)
                if corrupt:
                    out[pos+39] ^= 1
                Path("repacked-frame").write_bytes(extended_names(out) if extended else out)
                run(args.ref, "--audit", "repacked-frame", obj,
                    failure="uncaught exception" if bad else None)

            audit(24, 48)                       # no separate terminator
            audit(28, 52)                       # four more DW_CFA_nop
            audit(20, 44, bad=bool(end))         # four fewer, no terminator
            audit(20, 48, bad=bool(end))         # four fewer, plus terminator
            audit(20, 44, bad=True, corrupt=True)
            if target == "riscv64":
                audit(20, 44, extended=True, bad=bool(end))
            audit(16, 40, bad=True)             # outside the one-word rule
        print(target, "CFA padding and zero operands distinguished")
