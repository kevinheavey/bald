"""Equivalent ELF64 RELA, compact and implicit-addend inputs."""

from pathlib import Path
import struct
import zlib

from link_reference_phdr import without_sections
from link_reference_static import images
from link_reference_tools import assemble, at, named_sections, require, run, symbols

CREL = 0x40000014


def leb(value, signed=False):
    low, high = (-64, 64) if signed else (0, 128)
    data = bytearray()
    while not low <= value < high:
        data.append(128 | (value & 127))
        value >>= 7
    data.append(value & 127)
    return data


def compact(rows, scale, explicit):
    stream = leb(8*len(rows) + 4*explicit + scale)
    previous, base = 0, (0, 0, 0)
    for offset, code, symbol, addend in rows:
        require(offset % (1 << scale) == 0 and offset >= previous, offset)
        delta = (offset-previous) >> scale
        fields = symbol, code, addend if explicit else 0
        changes = [x-y for x, y in zip(fields, base)]
        flags = sum(1 << i for i, d in enumerate(changes) if d)
        stream += leb((delta << (2+explicit)) | flags)
        for change in changes:
            if change:
                stream += leb(change, True)
        previous, base = offset, fields
    return stream


def convert(path, sec, *, scale=0, explicit=True, rel=False, damaged=None):
    data = bytearray(Path(path).read_bytes())
    header, = named_sections(data, ".rela"+sec)
    target, = named_sections(data, sec)
    start, size = struct.unpack_from("<QQ", data, header+24)
    rows = list(struct.iter_unpack("<QIIq", data[start:start+size]))
    if not explicit:
        body, = struct.unpack_from("<Q", data, target+24)
        for offset, code, _, addend in rows:
            struct.pack_into("<q" if code == 1 else "<i", data, body+offset, addend)
    if rel:
        stream = b"".join(struct.pack("<QII", *row[:3]) for row in rows)
    else:
        stream = compact(rows, scale, explicit)
    if damaged is not None:
        stream = damaged(stream)
    require(len(stream) <= size, len(stream))
    data[start:start+len(stream)] = stream
    struct.pack_into("<I", data, header+4, 9 if rel else CREL)
    struct.pack_into("<Q", data, header+32, len(stream))
    struct.pack_into("<QQ", data, header+48, *((8, 16) if rel else (1, 1)))
    return data


def check_compressed(ref, producers):
    """The implicit addend of a compressed debug section is in its expanded contents."""
    start = assemble("crel-packed", """
        .global _start
        _start: mov $60,%eax
        syscall
        .section .debug_x,"",@progbits
        .fill 40,1,7
        .quad _start+5
    """)
    data = convert(start, ".debug_x", explicit=False)
    header, = named_sections(data, ".debug_x")
    offset, size = struct.unpack_from("<QQ", data, header+24)
    packed = struct.pack("<IIQQ", 1, 0, size, 1) + zlib.compress(bytes(data[offset:offset+size]))
    # Behind the compressed bytes are others, so a reader that takes the offset for one in them finds something.
    packed = packed.ljust(size+40, b"\x11")
    struct.pack_into("<Q", data, header+8, 0x800)
    struct.pack_into("<QQ", data, header+24, len(data), len(packed))
    Path("crel-packed.o").write_bytes(data+packed)
    for index, linker in enumerate([ref, *producers]):
        out = f"crel-packed-{index}"
        run(*([linker] if isinstance(linker, (str, Path)) else linker), "-o", out, "crel-packed.o")
        image = Path(out).read_bytes()
        header, = named_sections(image, ".debug_x")
        offset, length = struct.unpack_from("<QQ", image, header+24)
        value, = struct.unpack_from("<Q", image, offset+40)
        require(length == size and value == symbols(out)["_start"][0]+5, (linker, length, hex(value)))


def check_crel(ref, producers):
    # GNU ld doesn't implement compact x86-64 tables and applies
    # a different implicit-addend policy to nonstandard REL objects.
    native = [p for p in producers if p != "ld.bfd"]
    check_compressed(ref, native)
    start = assemble("crel-start", """
        .global _start
        _start: mov answer(%rip),%edi
        mov $60,%eax
        syscall
    """)
    answer = assemble("crel-answer", ".data; .global answer; answer: .long 42")
    run(ref, "-o", "original", start, answer)
    for case, explicit, rel in [("explicit", True, False), ("implicit", False, False),
                                 ("rel", False, True)]:
        obj = Path(f"crel-{case}.o")
        obj.write_bytes(convert(start, ".text", scale=1, explicit=explicit, rel=rel))
        inputs = [obj, answer]
        run(ref, "--check", "original", *inputs)
        for _, path in images(ref, native, "crel-"+case, inputs, 42):
            data = bytearray(path.read_bytes())
            run(ref, "--audit-stripped", without_sections(data), *inputs)
            data[at(data, symbols(path)["_start"][0])+2] ^= 1
            Path("wrong-addend").write_bytes(data)
            run(ref, "--audit", "wrong-addend", *inputs, failure="uncaught exception")
            run(ref, "--audit-stripped", without_sections(data), *inputs,
                failure="uncaught exception")

    got = assemble("crel-got", """
        .globl _start
        _start: mov answer@GOTPCREL(%rip),%rax
        mov (%rax),%edi
        mov $60,%eax
        syscall
    """)
    Path("compact-got.o").write_bytes(convert(got, ".text"))
    for flag in ([], ["--no-relax"]):
        case = "crel-got"+str(len(flag))
        images(ref, native, case, [*flag, "compact-got.o", answer], 42)

    # Increasing and decreasing addends, a repeated row with no changed
    # fields, a long offset delta, and both directions of symbol changes.
    data = assemble("crel-data", """
        .data
        .p2align 3
        .globl answer, other
        answer: .long 42,0
        other: .quad answer+128, answer+128, other-5, answer
        .zero 2080
        .quad other+8
    """)
    member = Path("compact-data.o")
    member.write_bytes(convert(data, ".data", scale=3))
    unused = assemble("crel-bad", ".data; .globl unused; unused: .quad _start")
    for name, flags in [("regular", "rcs"), ("thin", "rcsT")]:
        archive = Path(f"crel-{name}.a")
        run("ar", flags, archive, unused, member)
        invalid = convert(unused, ".data", damaged=lambda b: b[:-1])
        if name == "regular":
            raw = archive.read_bytes()
            before = Path(unused).read_bytes()
            require(raw.count(before) == 1, archive)
            archive.write_bytes(raw.replace(before, invalid))
        else:
            Path(unused).write_bytes(invalid)
        images(ref, native, "crel-"+name, [start, archive], 42)
        run(ref, "-o", "bad-chosen", "-u", "unused", start, archive, failure="CREL")

    for mutate in [lambda x: x[:-1], lambda x: x+b"\0", lambda _: b"\x80"*10,
                   lambda _: b"\xff"*9+b"\x02", lambda _: b"\x80\x01",
                   lambda x: x[:2]+b"\x7f"+x[3:]]:
        Path("malformed.o").write_bytes(convert(start, ".text", damaged=mutate))
        run(ref, "-o", "bad-table", "malformed.o", answer, failure="uncaught exception")

    print("Compact and implicit relocation tables, GOT selection, archive members and damage passed")
