"""Independent Zstd header fields and paired ELF64 reader/validator requests."""
from dataclasses import dataclass
from struct import pack

import dwarf_cases as dwarf
import miniz_cases
from ruzstd_cases import SHARD
from ruzstd_strict import HASH
import shard_cases as pool
from shard_trace import observe

# Include the limit of each short representation and both sides of the
# two-byte field's +256 bias. Larger widths can describe small windows.
WIDTHS = {
    1: (1, 2, 254, 255),
    2: (256, 257, 65790, 65791),
    4: (1, 255, 256, 65792, 131072),
    8: (2, 257, 65535, 131071),
}
DICTIONARIES = (0, 1, 2, 4)
MISSING = "zstd: Frame header specified dictionary id 0x1 that wasnt provided by add_dict() or reset_with_dict()"


def frame(data, width, dictionary, declared, identifier, checksum, rle):
    flag = tuple(WIDTHS).index(width) << 6 | 32 | DICTIONARIES.index(dictionary)
    if not 1 <= len(data) <= 131072 or (rle and data[:1] * len(data) != data):
        raise ValueError("expected a single nonempty raw or RLE block")
    trailer = b""
    if checksum is not None:
        flag |= 4
        trailer = pack("<I", checksum)
    encoded = declared - (256 if width == 2 else 0)
    head = SHARD[:4] + bytes([flag]) + identifier.to_bytes(dictionary, "little") + encoded.to_bytes(width, "little")
    block = (len(data) << 3) | (3 if rle else 1)
    return head + block.to_bytes(3, "little") + (data[:1] if rle else data) + trailer


@dataclass(frozen=True)
class Segment:
    name: str
    wire: bytes
    plain: bytes
    valid: bool
    dictionary: bool = False

    def direct(self):
        return dwarf.decode(self.name, 2, self.wire, len(self.plain), self.plain if self.valid else None)

    def section(self):
        section = dwarf.Section(dwarf.INFO, self.plain, align=8)
        return section, dwarf.wrap(section, 2, self.wire)

    def expansion(self):
        section, payload = self.section()
        return dwarf.expansion(self.name, 2, [payload], len(self.plain),
                               1 if self.valid else dwarf.BAD_STREAM[2], [section if self.valid else payload],
                               [self.plain] if self.valid else [])

    def read(self):
        _, payload = self.section()
        # Reader fallback uses a distinct checksum and frame-size policy.
        return pool.Case(self.name, 13, 2, len(self.plain), payload.data, b"" if self.dictionary else self.plain,
                         code=pool.OWNED if self.dictionary else 0, message=MISSING if self.dictionary else "",
                         first=0 if self.dictionary else 8, flags=pool.MODERN | pool.LLD)


def plain(n, rle):
    return b"v" * n if rle else bytes(range(256)) * (n // 256) + bytes(range(n % 256))


def samples(oracle):
    for width, sizes in WIDTHS.items():
        for n in sizes:
            for rle in (False, True):
                data = plain(n, rle)
                h = oracle.checksum(data, n)
                for dictionary in DICTIONARIES:
                    for shift in (-1, 0, 1):
                        amount = n + shift
                        encoded = amount - (256 if width == 2 else 0)
                        if not 0 <= encoded < 1 << (8 * width):
                            continue
                        for identifier in ((0, 1) if dictionary else (0,)):
                            for checksum in (None, h):
                                wire = frame(data, width, dictionary, amount, identifier, checksum, rle)
                                label = f"{width}-{n}-{int(rle)}-{dictionary}-{shift}-{identifier}"
                                name = f"{label}-{int(checksum is not None)}"
                                if oracle.matches(wire, data) != (identifier == 0 and shift == 0):
                                    raise ValueError(("unexpected libzstd result", name))
                                yield Segment(name, wire, data, not identifier and shift <= 0, bool(identifier))


def pairs(oracle):
    # The preallocation bound uses the remaining ELF destination, including
    # later frames. It need not equal the current frame's decoded length.
    for width, n in ((1, 123), (2, 322), (4, 65792), (8, 65535)):
        a = plain(n, False)
        b = b"last frame"
        left = oracle.checksum(a, n)
        right = oracle.checksum(b, len(b))
        for first in (-1, 0, 1, len(b), len(b) + 1):
            for second in (-1, 0, 1):
                for bad in range(4):
                    x = frame(a, width, 2, n + first, 0, left ^ (bad & 1), False)
                    y = frame(b, 1, 0, len(b) + second, 0, right ^ (bad >> 1), False)
                    name = f"pair-{width}-{first}-{second}-{bad}"
                    if (oracle.matches(x, a) != (first == 0 and bad & 1 == 0)
                            or oracle.matches(y, b) != (second == 0 and bad & 2 == 0)):
                        raise ValueError(("unexpected libzstd result", name))
                    yield Segment(name, x + y, a + b, first <= len(b) and second <= 0 and bad == 0)


def boundaries(oracle):
    # Native allocation gates, compressed length ratios and streaming
    # growth all occur before the fallback that accepts a flipped trailer.
    for n in (4095, 4096, 65537, 131071, 131072):
        for rle in (False, True):
            data = plain(n, rle)
            for bad in (0, 1):
                wire = frame(data, 4, 1, n, 0, oracle.checksum(data, n) ^ bad, rle)
                if oracle.matches(wire, data) != (bad == 0):
                    raise ValueError(("bad independent checksum", n, rle, bad))
                yield Segment(f"gate-{n}-{int(rle)}-{bad}", wire, data, not bad)


def all_segments(oracle):
    yield from samples(oracle)
    yield from pairs(oracle)
    yield from boundaries(oracle)


def deflate():
    for i, trace in enumerate(miniz_cases.traces()):
        piece = trace.piece
        if piece.operation == 1:
            yield dwarf.decode(f"match-{i}", 1, piece.data, piece.argument, piece.expected)


def trace(work, gdb, guest, oracle):
    # Both monomorphizations are in the selected guest. Distinguish
    # StreamingDecoder, decode_all, native bulk and native streaming.
    def check(item, bulk, streaming, fallback):
        writes = (len(item.plain) + 8191) // 8192 if fallback and not item.dictionary else 0
        observe(work, gdb, "rattle_unproved", guest, item.read(), {
            "zstd_sys::ZSTD_decompress::adapter": int(bulk),
            "zstd_sys::ZSTD_decompressStream::adapter": int(streaming),
            "ruzstd::decoding::frame::read_frame_header#5d1824aacb85f866": int(fallback),
            "ruzstd::decoding::frame::read_frame_header#aa0b4392f29f5b33": 0,
            HASH: writes,
        })

    for item in samples(oracle):
        if item.name.startswith("4-65792-0-1-") and item.name.endswith("-1"):
            check(item, True, False, item.name != "4-65792-0-1-0-0-1")
    for item in boundaries(oracle):
        n = len(item.plain)
        bulk = n >= 4096 and n <= len(item.wire) * 8
        stream = n >= 131072 and not bulk
        check(item, bulk, stream, not (bulk or stream) or not item.valid)
