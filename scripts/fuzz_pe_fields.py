"""Field maps of PDB (MSF) files and PE images, for structure-aware mutation.

Each map is a list of (file offset, width in bytes) for the integers a reader
trusts: counts, sizes, offsets and indices. Byte noise rarely lands on them
consistently, and a PDB scatters each stream over blocks, so a stream field's
file offset must be found through the directory.
"""

from __future__ import annotations

import random
import struct

MSF_MAGIC = b"Microsoft C/C++ MSF 7.00\r\n\x1aDS\0\0\0"

INTERESTING = [0, 1, 2, 0x7F, 0x80, 0xFF, 0xFFFF, 0x10000, 0x01000000, 0x10000000,
               0x7FFFFFFF, 0x80000000, 0xFFFFFFF0, 0xFFFFFFFF]


def pdb_fields(data):
    """The MSF superblock, directory, the PDB info stream, the TPI and IPI
    headers and leading records, and the DBI header and module records."""
    fields = [(32, 4), (36, 4), (40, 4), (44, 4), (52, 4)]
    try:
        if not data.startswith(MSF_MAGIC):
            return fields
        block, _, blocks, directory_size, _, directory_map = struct.unpack_from("<6I", data, 32)
        if block not in (512, 1024, 2048, 4096) or directory_map * block >= len(data):
            return fields
        count = -(-directory_size // block)
        directory_blocks = struct.unpack_from(f"<{count}I", data, directory_map * block)
        fields += [(directory_map * block + 4 * i, 4) for i in range(count)]

        def in_directory(offset):
            return directory_blocks[offset // block] * block + offset % block

        directory = b"".join(data[b * block:(b + 1) * block] for b in directory_blocks)[:directory_size]
        streams = struct.unpack_from("<I", directory, 0)[0]
        sizes = struct.unpack_from(f"<{streams}I", directory, 4)
        fields += [(in_directory(0), 4)] + [(in_directory(4 + 4 * i), 4) for i in range(streams)]
        at = 4 + 4 * streams
        layout = []
        for size in sizes:
            size = 0 if size == 0xFFFFFFFF else size
            count = -(-size // block)
            fields += [(in_directory(at + 4 * j), 4) for j in range(count)]
            layout.append((struct.unpack_from(f"<{count}I", directory, at), size))
            at += 4 * count

        def stream_field(index, offset, width=4):
            if index < len(layout) and offset + width <= layout[index][1]:
                pages = layout[index][0]
                fields.append((pages[offset // block] * block + offset % block, width))

        def stream_word(index, offset, width):
            pages = layout[index][0]
            return int.from_bytes(data[pages[offset // block] * block + offset % block:][:width], "little")

        for offset in range(0, 32, 4):  # info: version, signature, age, GUID
            stream_field(1, offset)
        for index in (2, 4):  # TPI, IPI: header, then records
            if index >= len(layout):
                continue
            for offset in range(0, 56, 4):
                stream_field(index, offset)
            offset, size = 56, layout[index][1]
            for _ in range(512):
                if offset + 4 > size:
                    break
                length = stream_word(index, offset, 2)
                stream_field(index, offset, 2)
                stream_field(index, offset + 2, 2)
                for inner in range(4, min(length + 2, 24), 4):
                    stream_field(index, offset + inner)
                offset += length + 2
        if len(layout) > 3 and layout[3][1] >= 64:  # DBI header and module records
            for offset in range(0, 64, 4):
                stream_field(3, offset)
            end = 64 + stream_word(3, 24, 4)
            offset = 64
            for _ in range(64):
                if offset + 64 > min(end, layout[3][1]):
                    break
                for inner in range(0, 64, 4):
                    stream_field(3, offset + inner)
                at = offset + 64
                for _ in range(2):  # module and object names
                    while at < layout[3][1] and stream_word(3, at, 1):
                        at += 1
                    at += 1
                offset = (at + 3) & ~3
    except (struct.error, IndexError, ValueError, ZeroDivisionError):
        pass
    return [(offset, width) for offset, width in fields if offset + width <= len(data)]


def pe_fields(data):
    """The file header, optional header data directories, section headers and
    export directory of a PE image."""
    fields = [(0x3C, 4)]
    try:
        pe = struct.unpack_from("<I", data, 0x3C)[0]
        if data[pe:pe + 4] != b"PE\0\0":
            return fields
        header = pe + 4
        fields += [(header, 2), (header + 2, 2), (header + 16, 2), (header + 18, 2)]
        sections = struct.unpack_from("<H", data, header + 2)[0]
        optional_size = struct.unpack_from("<H", data, header + 16)[0]
        optional = header + 20
        directories = optional + (112 if struct.unpack_from("<H", data, optional)[0] == 0x20B else 96)
        fields += [(optional, 2), (directories - 4, 4)]
        fields += [(directories + 4 * i, 4) for i in range(32)]
        spans = []
        for i in range(sections):
            at = optional + optional_size + 40 * i
            fields += [(at + 8, 4), (at + 12, 4), (at + 16, 4), (at + 20, 4), (at + 36, 4)]
            virtual_size, rva, raw_size, raw = struct.unpack_from("<4I", data, at + 8)
            spans.append((rva, max(virtual_size, raw_size), raw))

        def offset_of(rva):
            return next((raw + rva - start for start, size, raw in spans if start <= rva < start + size), None)

        exports = offset_of(struct.unpack_from("<I", data, directories)[0])
        if exports is not None:
            fields += [(exports + i, 4) for i in range(0, 40, 4)]
    except (struct.error, IndexError):
        pass
    return [(offset, width) for offset, width in fields if offset + width <= len(data)]


def set_field(b, fields):
    """Set one mapped field to an interesting value, or nudge its own."""
    offset, width = random.choice(fields)
    old = int.from_bytes(b[offset:offset + width], "little")
    value = random.choice(INTERESTING + [old + 1, old - 1, old + 4, old * 2, old << 8])
    b[offset:offset + width] = (value & ((1 << (8 * width)) - 1)).to_bytes(width, "little")
