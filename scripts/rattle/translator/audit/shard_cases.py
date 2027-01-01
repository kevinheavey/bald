"""Independent frame checks, Bald encoder fixtures and intentionally bad split hints."""
import ctypes as c
from dataclasses import dataclass
from pathlib import Path
from random import Random
import struct
import subprocess
import tempfile
import zlib

from deflate_cases import exact

SHARD = 256 << 10
MINIMUM = 4 << 20
MAGIC = bytes.fromhex("28 b5 2f fd 04 38")
MARKER = b"\0\0\xff\xff"
REQUEST = struct.Struct("<4BI4Q")
HEADER = struct.Struct("<BQQ")
LLD, ELF32, LEGACY, NOBITS, MODERN, BIG = 1, 2, 4, 8, 16, 32
LITERAL, OWNED, MISSING, CONTEXT, DECLINED = 1, 2, 3, 4, 5


@dataclass(frozen=True)
class Case:
    name: str
    op: int
    codec: int
    size: int
    wire: bytes
    plain: bytes = b""
    code: int = 0
    message: str = ""
    first: int = 0
    second: int = 0
    flags: int = LLD
    align: int = 1
    offset: int = 0
    span: int = 0
    threads: int = 4
    jobs: str = "none"

    def request(self, iterations=0):
        return REQUEST.pack(self.op, self.flags, self.threads, iterations, self.codec, self.size, self.align,
                            self.offset, self.span) + self.wire

    def validate(self, header, output):
        code, x, y = HEADER.unpack_from(header)
        diagnostic = header[HEADER.size:].decode()
        # A trailing star stands only for the wording of a dependency
        # error. Every byte is compared with original Cargo separately.
        valid = (diagnostic.startswith(self.message[:-1]) if self.message.endswith("*")
                 else diagnostic == self.message)
        if ((code, x, y) != (self.code, self.first, self.second) or not valid
                or (code in (LITERAL, OWNED, MISSING, CONTEXT) and not diagnostic)):
            raise ValueError((self.name, "reply", code, x, y, diagnostic[:400],
                              self.code, self.first, self.second, self.message))
        if self.op in (4, 5):
            if (len(output) != self.size or output[:len(self.plain)] != self.plain
                    or not 0 <= self.first <= len(self.wire) or self.second != len(self.plain)):
                raise ValueError((self.name, "member output"))
        elif output != self.plain:
            raise ValueError((self.name, "output", len(output), len(self.plain)))

    def trace(self, record):
        mask, peak, jobs, capacity, success = map(int, record.split())
        active = mask.bit_count()
        if self.jobs == "none":
            if (mask, peak, jobs, capacity, success) != (0, 0, 0, 0, 0):
                raise ValueError((self.name, "unexpected scheduling", record))
            return 0
        count = (self.size + SHARD - 1) // SHARD
        # A set of visited jobs can contain the short final job once,
        # or not at all. Check that exact geometry even on cancellation.
        shortfall = count * SHARD - self.size
        if (not 0 < peak <= active <= self.threads or mask >> self.threads or not active <= jobs <= count
                or not 0 <= success <= jobs or capacity > self.size
                or jobs * SHARD - capacity not in (0, shortfall)):
            raise ValueError((self.name, "invalid worker trace", record))
        # Failed indexed iterations can short-circuit in any order.
        if self.jobs == "complete":
            valid = jobs == success == count and capacity == self.size
        elif self.jobs == "reject":
            valid = success < jobs
        else:
            raise ValueError("unknown trace expectation")
        if not valid:
            raise ValueError((self.name, self.jobs, record))
        return peak


class Frames:
    """System libzstd is only an independent fixture producer and oracle."""
    def __init__(self):
        self.lib = c.CDLL("libzstd.so.1")
        for name, params in {
            "ZSTD_findFrameCompressedSize": [c.c_char_p, c.c_size_t],
            "ZSTD_decompress": [c.c_void_p, c.c_size_t, c.c_char_p, c.c_size_t],
            "ZSTD_compressBound": [c.c_size_t],
            "ZSTD_compress": [c.c_void_p, c.c_size_t, c.c_char_p, c.c_size_t, c.c_int],
        }.items():
            f = getattr(self.lib, name)
            f.restype = c.c_size_t
            f.argtypes = params

    def encode(self, plain):
        capacity = self.lib.ZSTD_compressBound(len(plain))
        out = c.create_string_buffer(capacity)
        n = self.lib.ZSTD_compress(out, capacity, plain, len(plain), 1)
        if not 0 < n <= capacity:
            raise ValueError("invalid independent frame")
        wire = out.raw[:n]
        if not self.matches(wire, plain):
            raise ValueError("invalid independent payload")
        return wire

    def matches(self, wire, plain):
        out = c.create_string_buffer(max(1, len(plain)))
        n = self.lib.ZSTD_decompress(out, len(plain), wire, len(wire))
        return n == len(plain) and out.raw[:n] == plain

    def split(self, wire, plain):
        pieces = []
        raw = c.c_char_p(wire)
        start = c.cast(raw, c.c_void_p).value
        i = 0
        while i < len(wire):
            n = self.lib.ZSTD_findFrameCompressedSize(c.cast(start + i, c.c_char_p), len(wire) - i)
            if not 0 < n <= len(wire) - i or not wire.startswith(MAGIC, i):
                raise ValueError("unexpected Bald frame boundary or header")
            offset = len(pieces) * SHARD
            frame = wire[i:i+n]
            if (offset and offset >= len(plain)) or not self.matches(frame, plain[offset:offset+SHARD]):
                raise ValueError("unexpected Bald frame bytes")
            pieces.append(frame)
            i += n
        if not pieces or len(pieces) * SHARD < len(plain):
            raise ValueError("missing Bald frames")
        return pieces


def sample(size):
    # Printable entropy is high enough for the 8x allocation bound,
    # but still gives the compressors genuine matches and coded blocks.
    return Random(101).randbytes(size).translate(bytes(i % 47 + 32 for i in range(256)))


def encoded(encoder, work, plain, frames):
    previous = None
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        root = Path(tmp)
        (root / "plain.bin").write_bytes(plain)
        for threads in (1, 4):
            run = subprocess.run([encoder, str(threads)], cwd=root, capture_output=True, timeout=90, check=True)
            if run.stdout or run.stderr or (root / "plain.bin").read_bytes() != plain:
                raise ValueError("unexpected encoder I/O")
            current = [(root / f"{s}.bin").read_bytes() for s in ("zlib", "stored", "zstd")]
            if previous is not None and current != previous:
                raise ValueError("encoder changed streams with thread count")
            previous = current
            for s in ("zlib", "stored", "zstd"):
                (root / f"{s}.bin").unlink()
    z, stored, zstd = current
    for member in (z, stored):
        if (not member.startswith(b"\x78\x01") or exact(member, 15) != plain
                or int.from_bytes(member[-4:], "big") != zlib.adler32(plain)):
            raise ValueError("incorrect Bald zlib stream or trailer")
    pieces = frames.split(zstd, plain)
    if len(pieces) != max(1, (len(plain) + SHARD - 1) // SHARD):
        raise ValueError("unexpected number of checksummed frames")
    return z, stored, pieces


def flip(data, offset=-1):
    pos = offset % len(data)
    return data[:pos] + bytes([data[pos] ^ 1]) + data[pos+1:]


def linked(plain):
    # The second piece copies a long suffix of the first. Sync flush
    # alone gives byte alignment but retains the encoder dictionary.
    data = plain[:SHARD] + plain[SHARD-8192:SHARD] + plain[SHARD+8192:]
    obj = zlib.compressobj(1, wbits=-15)
    pieces = []
    for offset in range(0, len(data), SHARD):
        flush = zlib.Z_FINISH if offset + SHARD >= len(data) else zlib.Z_SYNC_FLUSH
        pieces.append(obj.compress(data[offset:offset+SHARD]) + obj.flush(flush))
    try:
        zlib.decompressobj(-15).decompress(pieces[1])
    except zlib.error:
        pass
    else:
        raise ValueError("missing invalid-history negative control")
    wire = b"\x78\x01" + b"".join(pieces) + zlib.adler32(data).to_bytes(4, "big")
    if exact(wire, 15) != data or not pieces[0].endswith(MARKER):
        raise ValueError("invalid sync-flush control")
    return wire, data


def false_marker(stored, plain):
    # Change only stored payload bytes, recomputing the real trailer.
    pos = stored.index(plain[:128]) + 313
    changed = plain[:313] + MARKER + plain[317:]
    wire = stored[:pos] + MARKER + stored[pos + 4:-4] + zlib.adler32(changed).to_bytes(4, "big")
    if exact(wire, 15) != changed:
        raise ValueError("invalid embedded marker control")
    return wire, changed


def parallel(encoder, work, frames):
    """Predicted geometry, actual decoded sizes, invalid hints and fallbacks."""
    size = MINIMUM + 9389
    plain = sample(size)
    z, stored, pieces = encoded(encoder, work, plain, frames)
    zs = b"".join(pieces)
    for name, codec, wire in (("zlib", 1, z), ("stored", 1, stored), ("zstd", 2, zs)):
        direct = 5 + codec
        minimum = 4 if codec == 1 else 2
        yield Case(f"{name}-pieces", direct, codec, size, wire, plain, jobs="complete")
        yield Case(f"{name}-gated", direct, codec, size, wire, code=DECLINED, threads=minimum - 1)
        for workers in (1, 2, 3, 4):
            jobs = "complete" if workers >= minimum else "none"
            yield Case(f"{name}-eager-{workers}", 0, codec, size, wire, plain, threads=workers, jobs=jobs)
        yield Case(f"{name}-bfd", 1, codec, size, wire, plain, jobs="complete")
        yield Case(f"{name}-section", 13, codec, size, struct.pack("<IIQQ", codec, 7, size, 32) + wire,
                   plain, first=32, flags=MODERN | LLD, jobs="complete")
        for delta in [-1, 1]:
            yield Case(f"{name}-wrong-split-{delta}", direct, codec, size + delta, wire, code=DECLINED, jobs="reject")
            yield Case(f"{name}-wrong-size-{delta}", 0, codec, size + delta, wire, code=OWNED, message="*",
                       jobs="reject")
        yield Case(f"{name}-missing-trailer", direct, codec, size, wire[:-4], code=DECLINED,
                   jobs="reject" if codec == 1 else "none")
        yield Case(f"{name}-truncated", 0, codec, size, wire[:-4], code=OWNED,
                   message="zlib: Truncated input stream" if codec == 1 else "zstd: Failed to read checksum:*",
                   jobs="reject" if codec == 1 else "none")
        bad = flip(wire)
        if codec == 1:
            # A correct checksum on every local piece does not imply a
            # correct wrapper. All jobs succeed before the trailer fails.
            yield Case(f"{name}-bad-adler", direct, 1, size, bad, code=DECLINED, jobs="complete")
            yield Case(f"{name}-lld-checksum", 0, 1, size, bad, code=OWNED,
                       message="zlib: Adler32 checksum mismatch", jobs="complete")
            yield Case(f"{name}-bfd-checksum", 1, 1, size, bad, code=LITERAL,
                       message="invalid or truncated zlib stream", jobs="complete")
        else:
            if frames.matches(bad, plain):
                raise ValueError("independent decoder accepted bad Zstd checksum")
            # Upstream ruzstd reports the stored checksum without comparing
            # it. Bald's native decoder rejects this, then the real fallback
            # succeeds. Do not strengthen or weaken the caller's policy.
            yield Case("zstd-checksum-native", 14, 2, size, bad, code=DECLINED)
            yield Case("zstd-checksum-pieces", 7, 2, size, bad, plain, jobs="complete")
            yield Case("zstd-checksum-eager", 0, 2, size, bad, plain, jobs="complete")
            yield Case("zstd-checksum-serial", 2, 2, size, bad, plain)
    for name, (member, expected) in (("stored-marker", false_marker(stored, plain)),
                                     ("past-output", linked(plain))):
        yield Case(name, 6, 1, size, member, code=DECLINED, jobs="reject")
        for mode in (0, 1):
            yield Case(f"{name}-fallback-{mode}", mode, 1, size, member, expected, jobs="reject")
    unsplit = zlib.compress(plain, 1)
    if MARKER in unsplit[2:-4]:
        raise ValueError("unexpected marker in ordinary stream")
    yield Case("unsplit", 6, 1, size, unsplit, code=DECLINED)
    yield Case("unsplit-fallback", 0, 1, size, unsplit, plain)
    yield Case("zlib-tail", 6, 1, size, z + b"x", code=DECLINED, jobs="reject")
    yield Case("zlib-tail-native", 0, 1, size, z + b"x", plain, jobs="reject")
    yield Case("zstd-tail", 7, 2, size, zs + b"x", code=DECLINED)
    yield Case("zstd-tail-error", 0, 2, size, zs + b"x", code=OWNED, message="zstd: *")
    shifted = pieces[-1] + b"".join(pieces[:-1])
    reordered = plain[-9389:] + plain[:-9389]
    if not frames.matches(shifted, reordered):
        raise ValueError("invalid reordered frames")
    yield Case("short-first", 7, 2, size, shifted, code=DECLINED, jobs="reject")
    yield Case("short-first-fallback", 0, 2, size, shifted, reordered, jobs="reject")
    yield Case("zstd-complete-frame", 11, 2, size, zs, first=len(pieces[0]))
    for n in (MINIMUM - 1, MINIMUM):
        raw = plain[:n]
        wire, _, parts = encoded(encoder, work, raw, frames)
        for codec, stream in [(1, wire), (2, b"".join(parts))]:
            jobs = "complete" if n == MINIMUM else "none"
            yield Case(f"threshold-{codec}-{n}", 0, codec, n, stream, raw, jobs=jobs)
    raw = b"\0" * MINIMUM
    for codec, wire in [(1, zlib.compress(raw, 1)), (2, frames.encode(raw))]:
        if len(wire) * 8 >= len(raw):
            raise ValueError("expected high expansion")
        yield Case(f"ratio-{codec}", 5 + codec, codec, len(raw), wire, code=DECLINED)
        yield Case(f"ratio-fallback-{codec}", 0, codec, len(raw), wire, raw)
        yield Case(f"size-limit-{codec}", 0, codec, (1 << 32) + 1, wire, code=OWNED,
                   message="implausible decompressed size 4294967297")


def streams(frames):
    random = Random(738)
    for n in [0, 1, 4095, 4096, 4097, SHARD - 1, SHARD, SHARD + 1]:
        raw = random.randbytes(n)
        z = zlib.compress(raw, 1)
        more = zlib.compress(b"tail")
        joined = z + more
        for mode in (4, 5):
            yield Case(f"member-{mode}-{n}", mode, 1, n + 13, joined, raw, first=len(z), second=n)
            yield Case(f"member-bad-{mode}-{n}", mode, 1, n + 13, flip(z),
                       code=LITERAL if mode == 4 else DECLINED,
                       message="invalid or truncated zlib stream" if mode == 4 else "")
        yield Case(f"members-bfd-{n}", 3, 1, n + 4, joined, raw + b"tail")
        yield Case(f"members-lld-{n}", 2, 1, n + 4, joined, code=OWNED,
                   message=f"decompressed size {n} does not match header's {n + 4}")
        yield Case(f"members-truncated-{n}", 3, 1, n + 4, joined[:-1], code=LITERAL,
                   message="invalid or truncated zlib stream")
        yield Case(f"member-trailing-{n}", 3, 1, n, joined[:-1], raw)
        yield Case(f"members-size-{n}", 3, 1, n + 1, z, code=LITERAL,
                   message="decompressed size does not match header")
    for i in range(16):
        skip = struct.pack("<II", 0x184d2a50 + i, 7) + b"skip-me"
        x, y = frames.encode(b"hello"), frames.encode(b"world")
        yield Case(f"skip-{i}", 2, 2, 10, skip + x + skip + y + skip, b"helloworld")
        yield Case(f"bad-skip-{i}", 2, 2, 5, x + skip[:-1], code=MISSING,
                   message="truncated zstd skippable frame")
    yield Case("empty-zstd", 2, 2, 0, b"", code=LITERAL, message="missing zstd frame")
    yield Case("bad-frame", 2, 2, 0, b"1234", code=OWNED, message="zstd: BadMagicNumber(*")
    yield Case("unknown-codec", 2, 42, 32, b"", code=OWNED, message="unknown compression type 42")
    yield Case("impossible-zlib", 3, 1, 1 << 32, b"0", code=LITERAL, message="implausible decompressed size")
    tiny = b"abcde" * 7
    for codec, wire in [(1, zlib.compress(tiny)), (2, frames.encode(tiny))]:
        for i in range(len(wire)):
            yield Case(f"prefix-{codec}-{i}", 2, codec, len(tiny), wire[:i],
                       code=LITERAL if (codec, i) == (2, 0) else OWNED,
                       message="missing zstd frame" if (codec, i) == (2, 0) else "*")
    # Syntactic frame walk, including reserved block types, an RLE block,
    # embedded magic in raw payload and a short checksum.
    last = struct.pack("<I", len(MAGIC) * 8 + 1)[:3] + MAGIC
    prefix = MAGIC + struct.pack("<I", (77 << 3) | 2)[:3] + b"x"
    fake = prefix + last + b"abcd"
    yield Case("frame-scan", 11, 2, 0, fake + fake, first=len(fake))
    yield Case("reserved-block", 11, 2, 0, MAGIC + b"\x07\0\0abcd", code=DECLINED)
    for n in range(len(fake)):
        yield Case(f"frame-short-{n}", 11, 2, 0, fake[:n], code=DECLINED)


def rle_frame(n, window=104):
    """A Zstd frame without content size, dictionary or checksum, RFC 8878 §§3.1.1.1–2."""
    data = bytearray(MAGIC[:4] + bytes([0, window]))
    while True:
        length = min(n, 128 << 10)
        n -= length
        data.extend(((length << 3) | 2 | (n == 0)).to_bytes(3, "little"))
        data.append(65)
        if not n:
            return bytes(data)


def windows(frames):
    # Independently exercise the DCtx window cap and the caller's
    # incremental-growth threshold. 0x68 means 8 MiB, 0x69 means 9 MiB.
    boundary = 128 << 10
    for size in (0, 4096, boundary - 1, boundary, boundary + 1, 2 * boundary, 4 * boundary + 1):
        plain = b"A" * size
        for window in (104, 105):
            wire = rle_frame(size, window)
            if not frames.matches(wire, plain):
                raise ValueError("invalid window control")
            for mode in (14, 15):
                accepted = window == 104 and (mode == 15 or size >= boundary)
                yield Case(f"window-{window}-{size}-{mode}", mode, 2, size, wire, plain if accepted else b"",
                           code=0 if accepted else DECLINED)
            yield Case(f"window-{window}-{size}-full", 2, 2, size, wire, plain)
    # A skippable frame between two high-ratio streams also exercises
    # the case where all output space is full before input is exhausted.
    plain = b"A" * (2 * boundary + 1)
    skip = struct.pack("<II", 0x184d2a5f, 4) + b"skip"
    wire = rle_frame(boundary) + skip + rle_frame(boundary + 1) + skip
    if not frames.matches(wire, plain):
        raise ValueError("invalid skippable stream")
    for mode in (14, 15, 2):
        yield Case(f"stream-padded-{mode}", mode, 2, len(plain), wire, plain)
        for delta in (-1, 1):
            size = len(plain) + delta
            yield Case(f"stream-padded-size-{mode}-{delta}", mode, 2, size, wire,
                       code=OWNED if mode == 2 else DECLINED,
                       message=f"decompressed size {len(plain)} does not match header's {size}" if mode == 2 else "")
        yield Case(f"stream-padded-cut-{mode}", mode, 2, len(plain), wire[:-1],
                   code=MISSING if mode == 2 else DECLINED,
                   message="truncated zstd skippable frame" if mode == 2 else "")


def sections(frames):
    """ELF32 (including big-endian), widened ELF32, ELF64 and legacy ZLIB."""
    plain = sample(4413)
    size = len(plain)
    for codec, wire in ((1, zlib.compress(plain)), (2, frames.encode(plain))):
        for align in (0, 1, 64, 1 << 31):
            for bits in (32, 64):
                flags = MODERN | (ELF32 if bits == 32 else 0)
                header = (struct.pack("<III", codec, size, align) if bits == 32 else
                          struct.pack("<IIQQ", codec, 0x12345678, size, align))
                for lld in (0, LLD):
                    yield Case(f"section-{codec}-{bits}-{align}-{lld}", 8, codec, size, header + wire, plain,
                               first=align, flags=flags | lld)
                if bits == 32:
                    for endian, order in ((0, "<"), (BIG, ">")):
                        raw = struct.pack(order + "III", codec, size, align) + wire
                        yield Case(f"elf32-{codec}-{align}-{order}", 9, codec, size, raw, plain, flags=endian)
                        yield Case(f"elf32-flipped-{codec}-{align}-{order}", 9, codec, size, raw, code=DECLINED,
                                   flags=endian ^ BIG)
        for bits in (32, 64):
            flags = MODERN | (ELF32 if bits == 32 else 0)
            header = (struct.pack("<III", codec, size, 4) if bits == 32 else
                      struct.pack("<IIQQ", codec, 1, size, 4))
            for cut in range(len(header)):
                yield Case(f"truncated-header-{codec}-{bits}-{cut}", 8, codec, size, header[:cut],
                           code=MISSING, message="truncated compression header", flags=flags)
                if bits == 32:
                    yield Case(f"elf32-short-{codec}-{cut}", 9, codec, size, header[:cut], code=DECLINED)
        yield Case(f"elf32-truncated-payload-{codec}", 9, codec, size,
                   struct.pack("<III", codec, size, 8) + wire[:-1], code=DECLINED)
        yield Case(f"nobits-{codec}", 8, codec, size, b"", code=LITERAL,
                   message="NOBITS sections cannot be compressed", flags=NOBITS | MODERN)
        for align in (3, 15, 1 << 32, (1 << 64) - 1):
            yield Case(f"bad-align-{codec}-{align}", 8, codec, size,
                       struct.pack("<IIQQ", codec, 0, size, align) + wire, flags=MODERN,
                       code=OWNED, message=f"invalid decompressed section alignment {align}")
    z = zlib.compress(plain, 1)
    legacy = b"ZLIB" + struct.pack(">Q", size)
    yield Case("legacy", 8, 1, size, legacy + z, plain, first=128, flags=LEGACY, align=128)
    yield Case("legacy-lld", 8, 1, size, legacy + z, plain, first=0, flags=LEGACY | LLD, align=0)
    for n in range(12):
        yield Case(f"legacy-header-{n}", 8, 1, size, legacy[:n], code=LITERAL,
                   message="legacy .zdebug section without ZLIB header", flags=LEGACY)
    yield Case("legacy-magic", 8, 1, size, flip(legacy, 0) + z, code=LITERAL,
               message="legacy .zdebug section without ZLIB header", flags=LEGACY)
    yield Case("legacy-multi", 8, 1, size * 2, b"ZLIB" + struct.pack(">Q", size * 2) + z + z,
               plain + plain, first=1, flags=LEGACY)
    yield Case("legacy-lld-multi", 8, 1, size * 2, b"ZLIB" + struct.pack(">Q", size * 2) + z + z,
               code=OWNED, message=f"decompressed size {size} does not match header's {size * 2}", flags=LEGACY | LLD)
    yield Case("bad-compression", 8, 0, 0, struct.pack("<IIQQ", 7, 0, 0, 1), flags=MODERN,
               code=OWNED, message="unknown compression type 7")
    yield Case("alignment-before-type", 8, 0, 0, struct.pack("<III", 19, 12, 3), flags=MODERN | ELF32,
               code=OWNED, message="invalid decompressed section alignment 3")
    for i, (codec, size, prefix, overlap) in enumerate([
            (1, 32, b"xxxx", True), (1, 33, b"xxxx", False), (1, 16, b"\x78\x01", False),
            (2, 64, b"xxxx", True), (2, 65, b"xxxx", False), (2, 1, MAGIC, False)]):
        # Geometry is observable even if the body would fail to inflate.
        yield Case(f"geometry-{i}", 12, codec, size, struct.pack("<IIQQ", codec, 123, size, 8) + prefix,
                   bytes([overlap]), flags=MODERN | LLD, first=8, second=size)
    for i, (size, lld, expected) in enumerate([(65, 0, "implausible decompressed size"),
                                                ((1 << 32) + 1, LLD, "implausible decompressed size 4294967297")]):
        yield Case(f"geometry-size-{i}", 12, 1, size, struct.pack("<IIQQ", 1, 0, size, 8),
                   code=OWNED if lld else LITERAL, flags=MODERN | lld, message=expected)
    yield Case("geometry-limit", 12, 1, 1 << 32, struct.pack("<IIQQ", 1, 1, 1 << 32, 8), b"\0",
               flags=MODERN | LLD, first=8, second=1 << 32)
    yield Case("section-subrange", 10, 0, 0, b"abc123def", b"123", offset=3, span=3)
    yield Case("section-end", 10, 0, 0, b"abc", offset=3, span=0)
    yield Case("section-nobits", 10, 0, 0, b"x", flags=NOBITS, offset=2**64 - 1, span=5)
    yield Case("section-index", 10, 0, 1, b"x", code=OWNED, message="archive.o: section index 1 out of range")
    for i, (offset, length) in enumerate(((1, 2), (2, 0), (2**64 - 1, 3), (1, 2**64 - 1))):
        yield Case(f"section-overflow-{i}", 10, 0, 0, b"x", code=CONTEXT, offset=offset, span=length,
                   message="archive.o: section 0 data out of bounds")
