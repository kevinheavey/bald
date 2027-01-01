"""Validate the entire widened image, including REL addends from compressed targets."""
from dataclasses import dataclass, replace
import struct
from array import array
import zlib

from deflate_cases import exact
from elf32_files import File, Header, NOBITS, PROGBITS, REL, RELA, STRTAB, SYMTAB, compiled, make32
from section_cases import BAD, COMPRESSED, DEFER, REWRITE, Section, context, object_case
from shard_cases import Case, HEADER, MINIMUM, SHARD, encoded, flip, sample

RELOCATABLE = 64
NATIVE_RELA = struct.Struct("<QQq")


@dataclass(frozen=True)
class Image(Case):
    addends: tuple[int, ...] = ()
    swapped: int = 0
    aliases: int = 0

    def trace(self, record):
        if not self.swapped:
            return super().trace(record)
        mask, peak, jobs, size, done = map(int, record.split())
        if (not 0 < peak <= mask.bit_count() <= self.threads or mask >> self.threads or size != self.swapped
                or jobs != done or jobs != (size + 65535) // 65536):
            raise ValueError(("unexpected word chunks", record))
        return peak

    def validate(self, header, output):
        if self.code:
            return super().validate(header, output)
        if header != HEADER.pack(0, 0, 0):
            raise ValueError((self.name, "unexpected image error", header))
        src = File(self.wire)
        dst = File(output)
        if dst.narrow or dst.big or output[15] != 1:
            raise ValueError("not a widened little-endian ELF image")
        if ((src.kind, src.machine, src.flags, len(src.headers), src.name_index, src.names, 2 if src.big else 0)
                != (dst.kind, dst.machine, dst.flags, len(dst.headers), dst.name_index, dst.names, output[14])):
            raise ValueError("wrong image geometry or byte order")
        for index, (a, b) in enumerate(zip(src.headers, dst.headers, strict=True)):
            if (a.name, a.flags, a.align, a.link, a.info) != (b.name, b.flags, b.align, b.link, b.info):
                raise ValueError(("changed section identity", index))
            if b.offset % 8:
                raise ValueError("unaligned image section")
            if a.kind == NOBITS and a.size != b.size:
                raise ValueError("changed NOBITS size")
            if a.kind == SYMTAB and (b.stride != 24 or b.size * 16 != a.size * 24):
                raise ValueError("incorrect symbol widening")
            width = {5: 4, 0x6fffffff: 2, 0x6fff4c09: 8}.get(a.kind)
            if width and src.kind == 2 and src.big:
                words = array({2: "H", 4: "I", 8: "Q"}[width])
                words.frombytes(a.data)
                words.byteswap()
                if words.itemsize != width or words.tobytes() != b.data:
                    raise ValueError(("incorrect byte order", index))
            if a.kind == PROGBITS and a.flags & COMPRESSED:
                expected = a.data
                if self.op == 20 or src.kind == 3:
                    expected = b""
                elif src.big and len(expected) >= 12:
                    expected = struct.pack("<III", *struct.unpack_from(">III", expected)) + expected[12:]
                if b.data != expected:
                    raise ValueError(("wrong compressed header or changed stream", index))
            if a.kind in (REL, RELA) and self.op != 20 and src.kind == 1:
                self.relocations(a, b, src)
        if self.aliases:
            alias = dst.headers[1:-1]
            if len(alias) != self.aliases or len({h.offset for h in alias}) != 1:
                raise ValueError("non-shared aliases")
        if self.addends:
            rela = dst.headers[2]
            entries = list(NATIVE_RELA.iter_unpack(rela.data))
            if tuple(e[2] for e in entries) != self.addends:
                raise ValueError((self.name, "addends", entries, self.addends))

    def relocations(self, a, b, src):
        target = src.headers[a.info]
        compressed = target.flags & COMPRESSED or target.name.startswith(b".zdebug_")
        if not compressed and not self.flags & RELOCATABLE:
            return
        if (b.kind, b.stride) != (RELA, NATIVE_RELA.size):
            raise ValueError("unexpected wire table for compressed target")
        old = struct.Struct(src.endian + ("II" if a.kind == REL else "IIi"))
        for entry, (offset, info, addend) in zip(old.iter_unpack(a.data), NATIVE_RELA.iter_unpack(b.data), strict=True):
            if offset != entry[0] or info != ((entry[1] >> 8) << 32) | (entry[1] & 255):
                raise ValueError("changed relocation target or kind")
            if a.kind == RELA and src.machine != 42 and addend != entry[2]:
                raise ValueError("changed explicit addend")


def image(name, file, *, summary=False, relocated=False, addends=(), swapped=0, aliases=0):
    return Image(name, 20 if summary else 18, 0, len(file), file, flags=RELOCATABLE if relocated else 0,
                 addends=addends, swapped=swapped, aliases=aliases, jobs="swap" if swapped else "none")


def view(name, file, sections, **options):
    shaped = [replace(s, span=h.size, flags=h.flags) for s, h in zip(sections, file.headers, strict=True)]
    result = object_case(name, shaped, length=len(file.data), **options)
    if file.narrow:
        return replace(result, op=19, wire=file.data, size=len(file.data))
    # No widening is needed for native ELF64. Pass the real 64-byte
    # records, string table and full original file straight to the parser.
    return replace(result, wire=file.table + file.names + file.data,
                   size=len(file.data), offset=len(file.names), span=len(file.headers))


def compiler_inputs(work, frames):
    for arch, fmt, raw, file in compiled(work):
        label = arch + "-" + fmt
        if file.narrow:
            for relocated in (False, True):
                yield image(f"widen-{label}-{int(relocated)}", file.data, relocated=relocated)
            yield image("summary-" + label, file.data, summary=True)
        original = {h.name: h for h in raw.headers}
        sections = []
        for h in file.headers:
            expected = Section(h.name)
            payload = file.payload(h)
            if payload:
                codec, size, align, wire = payload
                target = original[h.name.replace(b".zdebug_", b".debug_", 1)]
                if (codec != (2 if fmt == "zstd" else 1) or size != len(target.data)
                        or (exact(wire, 15) != target.data if codec == 1 else not frames.matches(wire, target.data))):
                    raise ValueError(("incorrect compressed object", label, h.name))
                expected = replace(expected, expect=target.data, logical=size, alignment=align)
            sections.append(expected)
        yield view("eager-" + label, file, sections)
        lazy = [replace(s, pending=s.expect is not None) for s in sections]
        yield view("lazy-" + label, file, lazy, flags=REWRITE | DEFER | 1)


def section_file(machine, big, target, entries, *, explicit=False, **options):
    order = ">" if big else "<"
    layout = struct.Struct(order + ("IIi" if explicit else "II"))
    relocations = bytearray()
    for offset, kind, *addend in entries:
        relocations.extend(layout.pack(offset, 1 << 8 | kind, *addend))
    prefix = b".rela" if explicit else b".rel"
    symbol = struct.pack(order + "IIIBBH", 1, 0, 0, 0x10, 0, 0xfff1)
    return make32(machine, [
        target,
        Header(prefix + target.name, RELA if explicit else REL, 0, bytes(relocations), 4, 3, 1, layout.size),
        Header(b".symtab", SYMTAB, 0, bytes(16) + symbol, 4, 4, 1, 16),
        Header(b".strtab", STRTAB, 0, b"\0object\0"),
    ], big=big, **options)


def expectations(file, data, *, pending=False, alignment=16):
    sections = [Section(h.name) for h in file.headers]
    if data is not None:
        sections[1] = replace(sections[1], expect=data, logical=len(data), alignment=alignment, pending=pending)
    return sections


def records(frames):
    for machine, big in ((3, False), (40, False), (40, True), (42, False), (42, True), (20, True)):
        order = ">" if big else "<"
        # Signed, unaligned, instruction and out-of-range fields. Deliberately
        # put unrelated values in SH-4 RELA records that read the target.
        data = bytearray(sample(5553))
        struct.pack_into(order + "i", data, 0, -1234567)
        struct.pack_into(order + "hb", data, 5, -17485, -101)
        struct.pack_into(order + "IIIHH", data, 8, 0x7fffffeb, 0xebfffffe, 0xe30a0bc1, 0xf7ff, 0xfffe)
        explicit = machine in (42, 20)
        if machine == 3:
            rel = [(0, 1), (5, 20), (7, 22), (8, 2), (0, 0), (5550, 1), (0xffffffff, 22)]
            expected = (-1234567, -17485, -101, 0x7fffffeb, 0, 0, 0)
        elif machine == 40:
            rel = [(0, 2), (5, 5), (7, 8), (8, 42), (12, 28), (16, 43), (20, 10), (0, 255), (5550, 2)]
            expected = (-1234567, -17485, -101, -21, -8, 0xabc1 - 65536, -4, 0, 0)
        elif machine == 42:
            rel = [(0, 1, 123), (8, 2, 44), (12, 4, -54), (0, 255, 77), (5550, 1, 7)]
            expected = (-1234567, 0x7fffffeb, -54, 0, 0)
        else:
            rel = [(0, 1, -31), (8, 1, 78), (5550, 1, 99)]
            expected = (-31, 78, 99)
        data = bytes(data)
        z = zlib.compress(data)
        for fmt, name, flags, wire in (
            ("zlib", b".debug_info", COMPRESSED, struct.pack(order + "III", 1, len(data), 16) + z),
            ("zstd", b".debug_info", COMPRESSED, struct.pack(order + "III", 2, len(data), 16) + frames.encode(data)),
            ("legacy", b".zdebug_info", 0, b"ZLIB" + len(data).to_bytes(8, "big") + z),
            ("unwrapped", b".zdebug_info", 0, data),
        ):
            label = f"{machine}-{'be' if big else 'le'}-{fmt}"
            target = Header(name, PROGBITS, flags, wire, 16)
            file = File(section_file(machine, big, target, rel, explicit=explicit))
            for relocated in (False, True):
                yield image(f"addends-{label}-{int(relocated)}", file.data, relocated=relocated, addends=expected)
            yield image("keep-" + label, file.data, summary=True)
            for lazy in (False, True):
                sections = expectations(file, None if fmt == "unwrapped" else data, pending=lazy)
                yield view(f"read-{label}-{int(lazy)}", file, sections, flags=REWRITE | (DEFER if lazy else 0))


def invalid():
    for machine, big, kind in ((3, False, 1), (40, True, 2)):
        order = ">" if big else "<"
        data = struct.pack(order + "i", -9999) + sample(4147)
        n = len(data)
        z = zlib.compress(data)

        def wrap(stream=z, codec=1, size=n, alignment=16):
            return Header(b".debug_info", PROGBITS, COMPRESSED, struct.pack(order + "III", codec, size, alignment) + stream)

        def legacy(wire):
            return Header(b".zdebug_info", PROGBITS, 0, b"ZLIB" + wire, 16)

        for name, h, addend, cause, delayed in (
            ("short-header", replace(wrap(), data=wrap().data[:11]), 0, "truncated compression header", False),
            ("short-legacy", legacy(b""), 0, "legacy .zdebug section without ZLIB header", False),
            ("unknown", wrap(codec=77), 0, "unknown compression type 77", False),
            ("align", wrap(alignment=3), -9999, "invalid decompressed section alignment 3", False),
            ("adler", wrap(flip(z)), 0, BAD, True),
            ("legacy-adler", legacy(n.to_bytes(8, "big") + flip(z)), 0, BAD, True),
            ("truncated", wrap(z[:-1]), 0, BAD, True),
            ("dictionary", wrap(b"\x78\xbb\x00\x00\x00\x01" + z[2:]), 0, BAD, True),
            ("short", wrap(size=n + 1), 0, "decompressed size does not match header", True),
            ("zstd-empty", wrap(b"", codec=2), 0, "missing zstd frame", True),
        ):
            label = f"{name}-{machine}"
            file = File(section_file(machine, big, h, [(0, kind)]))
            yield image("discard-" + label, file.data, addends=(addend,))
            for lazy in (False, True):
                sections = expectations(file, None)
                message = context(h.name.decode(), cause)
                if lazy and delayed:
                    _, length, align, _ = file.payload(h)
                    sections[1] = replace(sections[1], expect=cause, pending=True, logical=length, alignment=align)
                    message = ""
                yield view(f"diagnose-{label}-{int(lazy)}", file, sections, flags=REWRITE | (DEFER if lazy else 0),
                           error=message)

        # Widening uses the one-stream decoder. The later BFD view walks
        # both members even though the earlier implicit addend was zero.
        pair = z + z
        mismatch = f"decompressed size {n} does not match header's {2 * n}"
        for label, target in (("modern", wrap(pair, size=n * 2)), ("legacy", legacy((2 * n).to_bytes(8, "big") + pair))):
            file = File(section_file(machine, big, target, [(0, kind)]))
            yield image(f"pair-widen-{label}-{machine}", file.data, addends=(0,))
            yield view(f"pair-bfd-{label}-{machine}", file, expectations(file, 2 * data))
            yield view(f"pair-lld-{label}-{machine}", file, expectations(file, None), flags=REWRITE | 1,
                       error=context(target.name.decode(), mismatch))

    def reject(name, wire, message, code=7):
        return Case("reject-" + name, 18, 0, len(wire), wire, code=code, message="member.o: " + message)

    payload = Header(b".debug_info", PROGBITS, COMPRESSED, b"\x00" * 12)
    good = make32(3, [payload])
    yield reject("short", good[:6], "file too small to be a 32-bit ELF file")
    yield reject("magic", b"?" + good[1:], "expected a 32-bit ELF file")
    for offset, value, error, code in (
        (6, 2, "invalid ELF version", 7),
        (40, 64, "unexpected ELF32 header size", 7),
        (5, 3, "unknown ELF byte order 3", 8),
        (16, 7, "unexpected 32-bit ELF type 7", 7),
        (32, 0, "section header table is missing or overlaps the ELF header", 7),
        (46, 64, "unexpected 32-bit section header size 64", 7),
        (48, 255, "section header table is outside the file", 7),
    ):
        yield reject(str(offset), good[:offset] + bytes([value]) + good[offset+1:], error, code)
    yield reject("unsupported", make32(999, [payload]),
                 "unsupported 32-bit machine 999 (only i386, x32, riscv32, ARM, sh4, loongarch32, m68k and ppc32)", 8)
    yield reject("order", make32(3, [payload], big=True),
                 "unsupported big-endian 32-bit machine 3 (only m68k, ppc32, ARM, riscv32 and sh4)", 8)
    yield reject("big-rel", section_file(20, True, payload, [(0, 1)]), "big-endian REL relocations are not supported")
    yield reject("outside", make32(3, [replace(payload, offset=0xfffffff8)]), "section content is outside the file")
    for tag, ty, table in (("rel", REL, "relocation"), ("rela", RELA, "relocation"), ("symbol", SYMTAB, "symbol")):
        yield reject(tag, make32(3, [payload, Header(b".bad", ty, 0, bytes(7))]),
                     table + " table is not a whole number of entries")
    yield reject("truncated-table", good[:-1], "section header table is outside the file")
    ext = bytearray(make32(3, [payload], extended=True))
    struct.pack_into("<I", ext, struct.unpack_from("<I", ext, 32)[0] + 20, 0xffffffff)
    yield reject("huge-count", bytes(ext), "section header table is outside the file")


def large():
    data = sample(8796)
    wire = struct.pack(">III", 1, len(data), 8) + zlib.compress(data)
    target = Header(b".debug_line", PROGBITS, COMPRESSED, wire, 4)
    for width, kind in ((2, 0x6fffffff), (4, 5), (8, 0x6fff4c09)):
        for n in [(1 << 20) - width, 1 << 20, (2 << 20) + width]:
            more = Header(b".table", kind, 0, sample(n), width, stride=width)
            image_bytes = make32(20, [target, more], big=True, kind=2)
            yield image(f"words-{n}-{width}", image_bytes, swapped=n if n >= 1 << 20 else 0)
    # Table count and name index both come from the null header.
    ext = make32(20, [target], big=True, extended=True)
    yield image("extended", ext)
    yield image("partial-shared", make32(20, [target], big=True, kind=3))
    yield image("partial-archive", make32(20, [target, more], big=True), summary=True)

    # The initial placement exceeds the linear budget. Identical aliases
    # share a single copy on the retry. Different kinds cannot share it.
    stream = zlib.compress(sample(24000))
    compressed = struct.pack("<III", 1, 24000, 8) + stream
    payload = replace(target, data=compressed, offset=52)
    same = replace(payload, data=b"", size=len(compressed))
    aliases = [payload] + [same] * 8
    yield image("aliases", make32(3, aliases), aliases=len(aliases))
    separate = [replace(h, kind=h.kind + i * 256) for i, h in enumerate(aliases)]
    yield Case("incompatible", 18, 0, 0, make32(3, separate), code=7,
               message="member.o: overlapping sections amplify the ELF32 image")


def parallel(encoder, work, frames):
    # A large executable uses copied placement in the original Rust, so
    # both controls can run all decompression and ordering steps directly.
    data = bytearray(sample(MINIMUM + 9389))
    offsets = (0, SHARD - 2, SHARD + 5, MINIMUM - 1, len(data) - 4)
    expected = (-340619, -70, 74, -88214, 184563)
    for pos, word in zip(offsets, expected, strict=True):
        struct.pack_into(">i", data, pos, word)
    data = bytes(data)
    member, stored, frames32 = encoded(encoder, work, data, frames)
    n = len(data)

    def target(codec, wire, name=b".debug_line"):
        return Header(name, PROGBITS, COMPRESSED, struct.pack(">III", codec, n, 16) + wire, 4)

    zstd = b"".join(frames32)
    if frames.matches(flip(zstd), data):
        raise ValueError("broken content checksum accepted by oracle")
    for name, codec, wire, addends in (
        ("deflate", 1, member, expected),
        ("stored", 1, stored, expected),
        ("failed-adler", 1, flip(member), (0,) * len(offsets)),
        ("frames", 2, zstd, expected),
        ("bad-zstd", 2, flip(zstd), expected),
    ):
        src = section_file(40, True, target(codec, wire), [(at, 2) for at in offsets], kind=2)
        yield image(f"spanning-{name}", src, addends=addends)
        file = File(src)
        failed = name == "failed-adler"
        yield view(f"parallel-{name}", file, expectations(file, None if failed else data),
                   inner=(n,), error=context(".debug_line", BAD) if failed else "")

    pair = File(make32(40, [target(1, member), target(2, zstd, b".debug_str")], kind=2, big=True))
    both = expectations(pair, data)
    both[2] = replace(both[1], name=b".debug_str")
    for workers in (1, 2, 4):
        active = (n,) * ((workers >= 2) + (workers >= 4))
        yield view(f"nested-exec-{workers}", pair, both, inner=active, threads=workers)
