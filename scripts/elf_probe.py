"""Minimal x86-64 ELF objects and load segments for linker capability probes."""

import struct


def probe_object(sections):
    """Append .shstrtab after the probe-specific sections, preserving their indices."""
    names = b"\0" + b"".join(section[0] + b"\0" for section in sections) + b".shstrtab\0"
    sections = [*sections, (b".shstrtab", 3, 0, names, 0, 0, 1, 0)]
    data = bytearray(64)
    headers = [bytes(64)]
    for name, kind, flags, body, link, info, alignment, stride in sections:
        data.extend(bytes((-len(data)) % alignment))
        offset = len(data)
        data.extend(body)
        headers.append(struct.pack("<IIQQQQIIQQ", names.index(name + b"\0"), kind,
                                   flags, 0, offset, len(body), link, info, alignment, stride))
    data.extend(bytes((-len(data)) % 8))
    shoff = len(data)
    data.extend(b"".join(headers))
    data[:64] = struct.pack("<16sHHIQQQIHHHHHH", b"\x7fELF\x02\x01\x01" + bytes(9),
                           1, 62, 1, 0, 0, shoff, 0, 64, 0, 0, 64, len(headers), len(sections))
    return data


def load_segments(data):
    """Yield file offset, virtual address and file-backed length of each PT_LOAD."""
    phoff, = struct.unpack_from("<Q", data, 32)
    stride, count = struct.unpack_from("<HH", data, 54)
    for index in range(count):
        kind, _, offset, address, _, size, _, _ = struct.unpack_from(
            "<IIQQQQQQ", data, phoff + index * stride)
        if kind == 1:
            yield offset, address, size
