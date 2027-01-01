"""Independent field packing and one or four Huffman streams, including partial writes."""
from collections import Counter
from dataclasses import dataclass
import random
from struct import pack, unpack_from

import ruzstd_huffman_cases as huffman
from ruzstd_fse_cases import field, number
from ruzstd_weights import description


def packed(kind, size, encoded=0, *, form=None):
    if not 0 <= kind < 4 or size < 0 or encoded < 0:
        raise ValueError((kind, size, encoded))
    if kind < 2:
        if encoded or form is not None or size >= 1 << 20:
            raise ValueError((size, encoded, form))
        if size < 32:
            return bytes([kind | size << 3])
        n = 2 if size < 4096 else 3
        return (kind | (4 if n == 2 else 12) | size << 4).to_bytes(n, "little")
    if form is None:
        form = 0
    if form not in range(4):
        raise ValueError(form)
    width = (10, 10, 14, 18)[form]
    if max(size, encoded) >= 1 << width:
        raise ValueError((size, encoded, form))
    return (kind | form << 2 | size << 4 | encoded << (4 + width)).to_bytes((4 + 2 * width) // 8, "little")


@dataclass(frozen=True)
class Case:
    raw: bytes
    source: bytes = b""
    prefix: bytes = b""
    mode: int = 1

    def request(self):
        return bytes([self.mode]) + field(self.raw) + field(self.source) + field(self.prefix)


class Header:
    def __init__(self):
        self.kind = self.size = self.streams = 0
        self.encoded = None

    def parse(self, raw, stats):
        if not raw:
            return 0, "GetBitsError(NotEnoughRemainingBits { requested: 2, remaining: 0 })"
        self.kind = raw[0] % 4
        form = raw[0] // 4 % 4
        need = ((1, 2, 1, 3) if self.kind < 2 else (3, 3, 4, 5))[form]
        stats[f"header{need}"] += 1
        if len(raw) < need:
            return need, f"NotEnoughBytes {{ have: {len(raw)}, need: {need} }}"
        word = int.from_bytes(raw[:need], "little")
        if self.kind < 2:
            self.size = word >> (3 if need == 1 else 4)
            self.encoded = None
            # Raw and RLE do not assign num_streams on reuse.
        else:
            width = 4 * need - 2
            self.streams = 1 if form == 0 else 4
            self.size = (word >> 4) % (1 << width)
            self.encoded = word >> (4 + width)
        return need, ""

    def snapshot(self):
        n = self.encoded if self.encoded is not None else 0xffffffff
        return pack("<BIIB", self.kind, self.size, n, self.streams)

    def decode(self, table, source, target, stats):
        stats[("raw", "rle", "compressed", "treeless")[self.kind]] += 1
        if self.kind == 0:
            if len(source) < self.size:
                raise ValueError("short raw caller input")
            target.extend(source[:self.size])
            return self.size, ""
        if self.kind == 1:
            target.extend(bytes([source[0]]) * self.size)
            return 1, ""
        if self.encoded is None:
            return 0, "MissingCompressedSize"
        if not self.streams:
            return 0, "MissingNumStreams"
        if self.encoded > len(source):
            raise ValueError("short compressed caller input")
        source = source[:self.encoded]
        if self.kind == 2:
            used, error = table.build(source, Counter())
            if error:
                return 0, f"HuffmanTableError({error})"
            source = source[used:]
        elif not table.width:
            return 0, "UninitializedHuffmanTable"
        if not table.entries:
            raise ValueError("invalid prior table")
        if self.streams == 4:
            if len(source) < 6:
                return 0, f"MissingBytesForJumpHeader {{ got: {len(source)} }}"
            a, b, c = unpack_from("<HHH", source)
            content = source[6:]
            need = a + b + c
            if need > len(content):
                return 0, f"MissingBytesForLiterals {{ got: {len(content)}, needed: {need} }}"
            groups = [content[:a], content[a:a + b], content[a + b:need], content[need:]]
        else:
            groups = [source]
        for i, group in enumerate(groups):
            stats[f"stream{i}"] += 1
            if not group or group[-1] == 0:
                return 0, "ExtraPadding { skipped_bits: 9 }"
            left = read_codes(table, group, target, stats)
            if left < 0:
                if self.streams == 4:
                    stats[f"overread{i}"] += 1
                    return 0, (f"BitstreamReadMismatch {{ read_til: {left - table.width}, "
                               f"expected: {-table.width} }}")
                stats["one_overread"] += 1
        if len(target) != self.size:
            return 0, f"DecodedLiteralCountMismatch {{ decoded: {len(target)}, expected: {self.size} }}"
        return self.encoded, ""


def read_codes(table, group, out, stats):
    # Count the useful bits above the low end. Read a fresh window for
    # each prefix and zero-extend its suffix when necessary.
    left = (len(group) - 1) * 8 + group[-1].bit_length() - 1
    stats[f"skip{8 - group[-1].bit_length()}"] += 1
    # A three-byte slice always covers the 11-bit window and its alignment.
    while left > 0:
        low = left - table.width
        byte = max(0, low // 8)
        word = int.from_bytes(group[byte:byte + 3], "little")
        window = word >> (low % 8) if low >= 0 else word << -low
        symbol, used = table.entries[window % (1 << table.width)]
        out.append(symbol)
        left -= used
    return left


def data(sessions):
    request = bytearray()
    response = bytearray()
    stats = Counter()
    for session in sessions:
        request += pack("<H", len(session))
        stats["sessions"] += 1
        header = Header()
        table = huffman.Table()
        for case in session:
            request += case.request()
            stats["cases"] += 1
            need, error = header.parse(case.raw, stats)
            response += bytes([need, 0 if error else need]) + field(error.encode()) + header.snapshot()
            if error:
                stats["parse_error"] += 1
            elif case.mode:
                if case.mode == 2:
                    header.encoded = None
                if case.mode == 3:
                    header.streams = 0
                out = bytearray(case.prefix)
                used, error = header.decode(table, case.source, out, stats)
                stats[error.split(" ")[0].split("(")[0] if error else "ok"] += 1
                stats["written"] += len(out) - len(case.prefix)
                if error and len(out) != len(case.prefix):
                    stats["partial"] += 1
                response += number(used) + field(error.encode()) + field(out) + table.snapshot()
    return bytes(request), bytes(response), stats


def streams(parts):
    if len(parts) == 1:
        return parts[0]
    if len(parts) != 4:
        raise ValueError(len(parts))
    return pack("<HHH", *(len(p) for p in parts[:3])) + b"".join(parts)


def compressed(size, data, form=0, *, reuse=False, prefix=b"", mode=1, tail=b""):
    return Case(packed(3 if reuse else 2, size, len(data), form=form),
                data + tail, prefix, mode)


def simple():
    # Three symbols: 00, 01, 1. A lone zero consumes one missing bit.
    tree = huffman.raw([1, 2])
    one = compressed(1, tree + b"\x02")
    four = compressed(1, tree + streams([b"\x02", b"\x01", b"\x01", b"\x01"]), 1)
    yield [one, four]
    yield [compressed(0, b"\x01", reuse=True)]
    yield [compressed(1, tree + b"\x03", tail=b"\x00"),
           compressed(8, streams([b"\x07"] * 4), 3, reuse=True),
           Case(packed(1, 5), b"\x19", b"\x01"), Case(packed(0, 3), b"xyz+"),
           compressed(0, b"\x01", 0, reuse=True)]
    yield [compressed(2, description(257) + b"\x07"), compressed(2, b"\x07", reuse=True)]
    yield [compressed(0, description(258) + b"\x01")]
    yield [Case(b""), Case(b"\x0e"), Case(b"\x0e\x00\x00", mode=0)]


def cases():
    yield from simple()
    rng = random.Random(0x1a9_047)
    # Every header byte, with each truncation and with excess data.
    for b in range(256):
        raw = bytes([b]) + rng.randbytes(10)
        yield [Case(packed(2, 49, 514, form=2), mode=0)] + [Case(raw[:i], mode=0) for i in range(7)]
    for kind in (0, 1):
        for n in (0, 1, 2, 17, 31, 32, 33, 4095, 4096, 4097, 65535, 131072):
            src = rng.randbytes(n if kind == 0 else 1)
            yield [Case(packed(kind, n), src + b"end", b"\x14" * (n % 9))]
    for form, bits in enumerate((10, 10, 14, 18)):
        for kind in (2, 3):
            for a in (0, 1, 2, (1 << bits) - 1):
                for b in (0, 1, 2, (1 << bits) - 1):
                    yield [Case(packed(kind, a, b, form=form), mode=0)]
    tree = huffman.raw([1, 2])
    for mode in (2, 3):
        yield [compressed(0, b"", mode=mode)]
    for n in range(6):
        yield [compressed(0, tree + bytes(n), 1)]
    for lengths in ((0xffff, 0xffff, 0xffff), (0, 0, 1), (1, 4, 2), (0, 256, 0), (513, 0, 7)):
        yield [compressed(0, tree + pack("<HHH", *lengths) + b"\x01" * (sum(lengths) % 5), 2)]
    for i in range(4):
        for last in (b"", b"\x00", b"\x80\x00", b"\x02", b"\x04", b"\x01"):
            parts = [b"\xff"] * 4
            parts[i] = last
            yield [compressed(28, tree + streams(parts), i % 3 + 1, prefix=b"A")]
    for n in range(252, 260):
        for form in range(4):
            content = streams([b"\xff"] * (1 if not form else 4))
            yield [compressed(7 if not form else 28, description(n) + content, form)]
    for width in range(1, 12):
        tree = huffman.raw(range(1, width + 1))
        for pad in range(8):
            payload = bytes([(1 << (8 - pad)) - 1])
            yield [compressed(7 - pad, tree + payload),
                   compressed(4 * (7 - pad), streams([payload] * 4), 2, reuse=True)]
        for j in range(32):
            form = j % 4
            parts = [rng.randbytes(2 * j) + bytes([rng.randrange(1, 256)])
                     for _ in range(4 if form else 1)]
            seq = streams(parts)
            trial = huffman.Table()
            trial.build(tree, Counter())
            expected = bytearray()
            for part in parts:
                if read_codes(trial, part, expected, Counter()) < 0 and form:
                    break
            if form == 1 and len(expected) + 3 >= 1024:
                form = 2
            yield [compressed(len(expected), tree + seq, form, tail=b"ignored"),
                   compressed(len(expected) + 1, seq, form, reuse=True),
                   compressed(len(expected) + 3, seq, form, reuse=True, prefix=b"pre")]
    for n in (4096, 16383, 16384, 131072):
        # Nonzero high bytes of the jump fields, longest size format.
        content = [bytes([x]) * (n // 4) + b"\x01" for x in (1, 2, 3, 4)]
        tree = description(255)
        yield [compressed(n, tree + streams(content), 3), compressed(n, streams(content), 3, reuse=True)]
