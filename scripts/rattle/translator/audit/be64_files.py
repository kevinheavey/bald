"""Produce real and synthetic big-endian ELF64 objects. Check bytes independently."""
from pathlib import Path
from struct import Struct, pack, pack_into
import subprocess
import tempfile

from elf32_files import File, Header, MAGIC, NOBITS, STRTAB, require
from elf32_source import CASE
from section_cases import COMPRESSED

ELF = "HHIQQQIHHHHHH"
SHDR = "IIQQQQIIQQ"
PHDR = "IIQQQQQQ"
TABLE = Struct(">" + SHDR)
PROPERTY, RELRO = 0x6474e553, 0x6474e552
VERSYM, PROFILE = 0x6fffffff, 0x6fff4c09
# The precedence fixtures have one hash bloom word, one Verdef and
# one Verneed, each with one auxiliary record and no successor.
SINGLE = {0x6ffffff6: "4IQ3I", 0x6ffffffd: "HHHHIIIII", 0x6ffffffe: "HHIIIIHHII"}


def compiled(work):
    with tempfile.TemporaryDirectory(dir=work) as directory:
        root = Path(directory)
        (root / "probe.c").write_bytes((CASE / "probe.c").read_bytes())

        def run(*cmd):
            r = subprocess.run(cmd, cwd=root, check=True, capture_output=True, timeout=60)
            if r.stdout or r.stderr:
                raise ValueError(("unexpected BE64 fixture output", r.stdout, r.stderr))

        for arch, machine in (("s390x", 22), ("sparcv9", 43), ("aarch64_be", 183)):
            run("clang", f"--target={arch}-unknown-linux-gnu", "-fdebug-compilation-dir=/fixture",
                "-O1", "-fno-pic", "-fno-pie", "-gdwarf-4", "-c", "probe.c", "-o", "plain.o")
            original = File((root / "plain.o").read_bytes())
            if not original.big or original.narrow or original.machine != machine or original.kind != 1:
                raise ValueError("wrong BE64 fixture target")
            yield arch, "plain", original, original
            for fmt in ("zlib", "zstd"):
                run("llvm-objcopy", f"--compress-debug-sections={fmt}", "plain.o", "coded.o")
                result = File((root / "coded.o").read_bytes())
                if not any(result.payload(h) for h in result.headers):
                    raise ValueError(("absent compressed sections", arch, fmt))
                yield arch, fmt, original, result
                (root / "coded.o").unlink()


def make(sections, *, machine=22, extended=False, kind=1, phdrs=(), alias=()):
    names = bytearray(b"\0")
    offsets = [0]
    for h in (*sections, Header(b".shstrtab", STRTAB, 0, b"")):
        offsets.append(len(names))
        names.extend(h.name + b"\0")
    headers = [Header(b"", 0, 0, b"", align=0), *sections, Header(b".shstrtab", STRTAB, 0, bytes(names))]
    rows = []
    data = bytearray(64)
    for row in phdrs:
        data.extend(pack(">" + PHDR, *row))
    for i, h in enumerate(headers):
        data.extend(bytes(-len(data) % min(8, max(1, h.align))))
        start = h.offset if h.offset is not None else len(data)
        size = h.size if h.size is not None else len(h.data)
        link = h.link
        if not i:
            start = 0
            if extended:
                size, link = len(headers), len(headers) - 1
        elif i in alias:
            start, size = rows[1][4:6]
        elif h.kind != NOBITS:
            data.extend(h.data)
        rows.append((offsets[i], h.kind, h.flags, 0, start, size, link, h.info, h.align, h.stride))
    data.extend(bytes(-len(data) % 8))
    data[:16] = MAGIC + bytes([2, 2, 1, 3]) + bytes(8)
    pack_into(">" + ELF, data, 16, kind, machine, 1, 0, 64 if phdrs else 0, len(data), 0, 64, 56 if phdrs else 0,
              len(phdrs), 64, 0 if extended else len(rows), 65535 if extended else len(rows) - 1)
    for row in rows:
        data.extend(TABLE.pack(*row))
    return bytes(data)


def convert(buf, start, size, fmt):
    before, after = Struct(">" + fmt), Struct("<" + fmt)
    if size < 0 or size + start > len(buf):
        raise ValueError("unexpected fixture range")
    for pos in range(start, start + size - before.size + 1, before.size):
        after.pack_into(buf, pos, *before.unpack_from(buf, pos))


def payload(data, h):
    """Decode fields by ELF kind. Partial records and opaque payloads stay put."""
    out = bytearray(data)
    fields = {2: "IBBHQQ", 11: "IBBHQQ", 4: "QQq", 9: "QQ", 6: "QQ", 17: "I", 18: "I", 19: "Q",
              5: "Q" if h.stride == 8 else "I", VERSYM: "H", PROFILE: "Q"}
    if h.kind in fields:
        convert(out, 0, len(out), fields[h.kind])
    elif h.kind in SINGLE:
        if len(out) != Struct(">" + SINGLE[h.kind]).size:
            raise ValueError("unexpected GNU table fixture")
        convert(out, 0, len(out), SINGLE[h.kind])
    elif h.flags & COMPRESSED:
        convert(out, 0, min(24, len(out)), "IIQQ")
    return out


def full(file):
    if file.narrow or not file.big or file.kind == 3:
        raise ValueError("need a complete big-endian object")
    data = bytearray(file.data)
    _, _, _, _, phoff, shoff, _, _, width, count, _, _, _ = Struct(">" + ELF).unpack_from(data, 16)
    convert(data, 16, 48, ELF)
    if phoff and width == 56 and phoff + width * count <= len(data):
        convert(data, phoff, width * count, PHDR)
    convert(data, shoff, len(file.table), SHDR)
    seen = set()
    for h in file.headers[1:]:
        key = h.offset, h.size, h.kind, h.flags & COMPRESSED, h.stride
        if not h.size or h.kind == NOBITS or key in seen:
            continue
        seen.add(key)
        data[h.offset:h.offset + h.size] = payload(require(data, h.offset, h.size), h)
    data[5], data[14] = 1, 2
    return bytes(data)


def partial(file, keep, aliases=None):
    """Construct the expected image from explicit retained sections and aliases.

    Deliberately independent of the selection predicate and retry limit.
    """
    aliases = {} if aliases is None else aliases
    eh = list(Struct(">" + ELF).unpack_from(file.data, 16))
    complete = list(TABLE.iter_unpack(file.table))
    program = Struct(">" + PHDR)
    phdrs = [list(p) for p in program.iter_unpack(require(file.data, eh[4], eh[8] * eh[9]))
             if p[0] in (PROPERTY, RELRO)]
    output = bytearray(file.data[:64]) + bytearray(program.size * len(phdrs))
    output[5], output[14] = 1, 2

    def append(data):
        output.extend(bytes(-len(output) % 8))
        pos = len(output)
        output.extend(data)
        return pos

    for i, p in enumerate(phdrs):
        if p[0] == PROPERTY:
            p[2] = append(require(file.data, p[2], p[5]))
        pack_into("<" + PHDR, output, 64 + i * program.size, *p)
    starts = {}
    for i, h in enumerate(file.headers):
        if not i or h.kind == NOBITS or not h.size:
            continue
        if i in aliases:
            if aliases[i] not in starts or h.data != file.headers[aliases[i]].data:
                raise ValueError("wrong expected alias")
            offset = starts[aliases[i]]
        elif i in keep or i == file.name_index:
            offset = append(payload(h.data, h))
            starts[i] = offset
        else:
            offset = 0
        row = list(complete[i])
        row[4], row[5] = offset, h.size if offset else 0
        complete[i] = tuple(row)
    eh[4], eh[9] = (64 if phdrs else 0), len(phdrs)
    eh[5] = append(b"".join(pack("<" + SHDR, *row) for row in complete))
    pack_into("<" + ELF, output, 16, *eh)
    return bytes(output)
