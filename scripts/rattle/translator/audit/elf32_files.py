"""Create and inspect real ELF objects for the compressed-input comparison."""
from dataclasses import dataclass
from pathlib import Path
import struct
import subprocess
import tempfile

from elf32_source import CASE
from section_cases import COMPRESSED

MAGIC = b"\x7fELF"
REL, RELA, PROGBITS, SYMTAB, STRTAB, NOBITS = 9, 4, 1, 2, 3, 8


@dataclass(frozen=True)
class Header:
    name: bytes
    kind: int
    flags: int
    data: bytes
    align: int = 1
    link: int = 0
    info: int = 0
    stride: int = 0
    offset: int | None = None
    size: int | None = None


def require(data, offset, size):
    end = offset + size
    if offset < 0 or size < 0 or end > len(data):
        raise ValueError(("ELF extent", offset, size, len(data)))
    return data[offset:end]


class File:
    """Independent field reader for generated inputs and two-class comparisons."""
    def __init__(self, data):
        if data[:4] != MAGIC or data[4:5] not in (b"\x01", b"\x02") or data[5:6] not in (b"\x01", b"\x02"):
            raise ValueError("wrong ELF identification")
        self.data = data
        self.narrow = data[4] == 1
        self.big = data[5] == 2
        self.endian = ">" if self.big else "<"
        header = struct.Struct(self.endian + ("HHIIIIIHHHHHH" if self.narrow else "HHIQQQIHHHHHH"))
        table = struct.Struct(self.endian + ("10I" if self.narrow else "IIQQQQIIQQ"))
        self.kind, self.machine, version, _, _, off, self.flags, size, _, _, width, count, names = header.unpack_from(data, 16)
        if version != 1 or size != header.size + 16 or width != table.size or off < size:
            raise ValueError("invalid fixture section table")
        first = table.unpack(require(data, off, width))
        count = count or first[5]
        if names == 0xffff:
            names = first[6]
        if not count or names >= count:
            raise ValueError("invalid name table index")
        self.table = require(data, off, count * width)
        fields = list(table.iter_unpack(self.table))
        self.names = require(data, *fields[names][4:6])
        self.headers = []
        self.name_index = names
        for name, kind, flags, _, start, n, link, info, align, stride in fields:
            if name >= len(self.names) or b"\0" not in self.names[name:]:
                raise ValueError("wrong name offset")
            ident = self.names[name:].split(b"\0", 1)[0]
            raw = b"" if kind == NOBITS else require(data, start, n)
            self.headers.append(Header(ident, kind, flags, raw, align, link, info, stride, start, n))

    def payload(self, h):
        if h.flags & COMPRESSED:
            record = struct.Struct(self.endian + ("III" if self.narrow else "IIQQ"))
            fields = record.unpack_from(h.data)
            return fields[0], fields[-2], max(fields[-1], 1), h.data[record.size:]
        if h.name.startswith(b".zdebug_") and h.data.startswith(b"ZLIB"):
            return 1, struct.unpack_from(">Q", h.data, 4)[0], max(h.align, 1), h.data[12:]
        return None


def make32(machine, sections, *, big=False, kind=1, extended=False):
    order = ">" if big else "<"
    names = bytearray(b"\0")
    name_indexes = [0]
    table = [Header(b"", 0, 0, b"", 0)]
    for section in (*sections, Header(b".shstrtab", STRTAB, 0, b"")):
        name_indexes.append(len(names))
        names.extend(section.name + b"\0")
        table.append(section)
    table[-1] = Header(b".shstrtab", STRTAB, 0, bytes(names))
    buf = bytearray(52)
    headers = bytearray()
    for i, h in enumerate(table):
        buf.extend(bytes(-len(buf) % min(8, max(1, h.align))))
        at = h.offset if h.offset is not None else len(buf)
        size = h.size if h.size is not None else len(h.data)
        link = h.link
        if i == 0:
            at = 0
            if extended:
                size, link = len(table), len(table) - 1
        headers.extend(struct.pack(order + "10I", name_indexes[i], h.kind, h.flags, 0, at, size,
                                   link, h.info, h.align, h.stride))
        if h.kind != NOBITS:
            buf.extend(h.data)
    buf.extend(bytes(-len(buf) % 4))
    ident = MAGIC + bytes([1, 2 if big else 1, 1, 3]) + bytes(8)
    struct.pack_into(order + "16sHHIIIIIHHHHHH", buf, 0, ident, kind, machine, 1, 0, 0, len(buf), 0,
                     52, 0, 0, 40, 0 if extended else len(table), 0xffff if extended else len(table) - 1)
    return bytes(buf + headers)


def compiled(work):
    """Use LLVM for both byte orders and binutils for the legacy spelling."""
    source = (CASE / "probe.c").read_bytes()
    with tempfile.TemporaryDirectory(dir=work) as folder:
        root = Path(folder)
        (root / "probe.c").write_bytes(source)

        def run(command):
            result = subprocess.run(command, cwd=root, capture_output=True, timeout=45, check=True)
            if result.stderr or result.stdout:
                raise ValueError(("unexpected fixture compiler output", command, result.stderr[:512]))

        for target, machine, big in (("i386", 3, False), ("armv7", 40, False),
                                     ("armebv7", 40, True), ("powerpc", 20, True), ("x86_64", 62, False)):
            os = "linux-gnueabi" if machine == 40 else "linux-gnu"
            run(["clang", f"--target={target}-unknown-{os}", "-fdebug-compilation-dir=/fixture", "-O1",
                 "-fno-pic", "-fno-pie", "-gdwarf-4", "-c", "probe.c", "-o", "plain.o"])
            original = File((root / "plain.o").read_bytes())
            if (original.machine, original.big, original.narrow) != (machine, big, machine != 62):
                raise ValueError("wrong ELF target")
            yield target, "raw", original, original
            modes = ["zlib", "zstd"]
            if machine in (3, 62):
                modes.append("zlib-gnu")
            for fmt in modes:
                command = "objcopy" if fmt == "zlib-gnu" else "llvm-objcopy"
                run([command, f"--compress-debug-sections={fmt}", "plain.o", "compressed.o"])
                compressed = File((root / "compressed.o").read_bytes())
                if not any(compressed.payload(h) for h in compressed.headers):
                    raise ValueError(("no compressed debug sections", target, fmt))
                yield target, fmt, original, compressed
                (root / "compressed.o").unlink()
            (root / "plain.o").unlink()
        if (root / "probe.c").read_bytes() != source:
            raise ValueError("fixture changed")
