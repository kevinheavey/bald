"""Predict private Huffman tables, partial errors and bit positions from the wire."""
from collections import Counter
from dataclasses import dataclass
import random
from struct import pack

import ruzstd_fse_cases as fse
from ruzstd_fse_cases import field, number
from ruzstd_weights import description


def words(values):
    return number(len(values)) + pack(f"<{len(values)}I", *values)


def raw(weights, padding=0):
    if not 1 <= len(weights) <= 128:
        raise ValueError(weights)
    ns = list(weights)
    if any(not 0 <= n <= 15 for n in [*ns, padding]):
        raise ValueError("weights and padding must be nibbles")
    if len(ns) % 2:
        ns.append(padding)
    return bytes([127 + len(weights)]) + bytes((x << 4) | y for x, y in zip(ns[::2], ns[1::2]))


def compressed(log, probs, stream):
    src, end = fse.encode(log, probs)
    body = src[:(end + 7) // 8] + stream
    if len(body) > 127:
        raise ValueError(len(body))
    return bytes([len(body)]) + body


class HighBits:
    def __init__(self, stream):
        self.bits = int.from_bytes(stream, "little")
        self.left = len(stream) * 8

    def take(self, width):
        self.left -= width
        value = self.bits >> self.left if self.left >= 0 else self.bits << -self.left
        return value % (1 << width)


class Table:
    def __init__(self):
        self.width = 0
        self.weights = []
        self.bits = []
        self.ranks = []
        self.indexes = []
        self.entries = []
        self.log = 0
        self.probs = []
        self.fse = []

    def snapshot(self, *, copied=False):
        # Reinitialization copies rank_indexes but leaves bit_ranks empty.
        return (bytes([self.width]) + field(bytes(self.weights)) + field(bytes(self.bits))
                + words([] if copied else self.ranks) + words(self.indexes) + number(len(self.entries))
                + bytes(x for pair in self.entries for x in pair) + fse.table(self.log, self.probs, self.fse))

    def interleaved(self, stream, stats):
        bits = HighBits(stream)
        padding = bits.left - bits.bits.bit_length()
        if padding >= 8 or not stream:
            return "ExtraPadding { skipped_bits: 9 }"
        bits.take(padding + 1)
        stats[f"padding{padding}"] += 1
        active, other = (self.fse[bits.take(self.log)] for _ in range(2))
        self.weights = []
        for i in range(256):
            sym, width, base = active
            self.weights.append(sym)
            next_index = base + bits.take(width)
            if bits.left < 0:
                self.weights.append(other[0])
                stats[f"exit{i % 2}"] += 1
                stats["weights"] += len(self.weights)
                return ""
            active, other = other, self.fse[next_index]
        return "TooManyWeights { got: 256 }"

    def read(self, src, stats):
        if not src:
            return 0, "SourceIsEmpty"
        h, body = src[0], src[1:]
        if h >= 128:
            stats["raw"] += 1
            size = h - 127
            need = (size + 1) // 2
            if len(body) < need:
                self.weights = (self.weights + [0] * size)[:size]
                return 0, f"NotEnoughBytesInSource {{ got: {len(body)}, need: {need} }}"
            self.weights = [x for v in body[:need] for x in (v >> 4, v & 15)][:size]
            return 1 + need, ""
        stats["compressed"] += 1
        if h > len(body):
            return 0, f"NotEnoughBytesForWeights {{ got_bytes: {len(body)}, expected_bytes: {h} }}"
        # The distribution parser sees the whole remaining source, even
        # bytes past the declared weight block. Check length afterwards.
        self.log, self.probs, used, error = fse.parse(body, 6, 255, Counter())
        if error:
            if self.log > 6:
                reason = f"AccLogTooBig {{ got: {self.log}, max: 6 }}"
            elif error == fse.too_many(len(self.probs)):
                reason = f"TooManySymbols {{ got: {len(self.probs)} }}"
            else:
                reason = f"GetBitsError({error})"
            return 0, f"FSETableError({reason})"
        self.fse = list(fse.spread(self.log, self.probs))
        if used > h:
            return 0, f"FSETableUsedTooManyBytes {{ used: {used}, available_bytes: {h} }}"
        error = self.interleaved(body[used:h], stats)
        return (0 if error else 1 + h), error

    def expand(self):
        self.bits = [0] * (len(self.weights) + 1)
        for w in self.weights:
            if w > 11:
                return f"WeightBiggerThanMaxNumBits {{ got: {w} }}"
        total = sum(1 << (w - 1) for w in self.weights if w)
        if not total:
            return "MissingWeights"
        width = total.bit_length()
        left = (1 << width) - total
        if left.bit_count() != 1:
            return f"LeftoverIsNotAPowerOf2 {{ got: {left} }}"
        self.bits = [width + 1 - w if w else 0 for w in self.weights + [left.bit_length()]]
        self.width = width
        if width > 11:
            return f"MaxBitsTooHigh {{ got: {width} }}"
        self.ranks = [self.bits.count(i) for i in range(width + 1)]
        # Canonical Huffman order starts with longest codes. Materialize
        # each symbol in order without using the decoder's rank indexing.
        self.indexes = [1 << width] + [0] * width
        for n in range(width, 0, -1):
            for s, length in enumerate(self.bits):
                if length == n:
                    self.entries.extend([(s % 256, n)] * (1 << (width - n)))
            self.indexes[n] = len(self.entries)
        if len(self.entries) != (1 << width):
            raise ValueError("incomplete canonical tree")
        return ""

    def build(self, src, stats):
        self.entries = []
        used, error = self.read(src, stats)
        error = error or self.expand()
        if error:
            stats[error.split(" ")[0].split("(")[0]] += 1
            return 0, error
        stats["tables"] += 1
        stats["entries"] += len(self.entries)
        stats[f"width{self.width}"] += 1
        return used, ""

    def decode(self, stream, steps, stats):
        bits = HighBits(stream)
        out = bytearray(8)
        # Read a fresh window at each prefix instead of shifting old state.
        offset = 0
        advance = self.width
        for _ in range(steps + 1):
            bits.left = 8 * len(stream) - offset
            state = bits.take(self.width)
            symbol, length = self.entries[state]
            out += pack("<BBQq", advance, symbol, state, bits.left)
            if bits.left < 0:
                stats["padded"] += 1
            stats["states"] += 1
            offset += length
            advance = length
        return out


@dataclass(frozen=True)
class Case:
    wire: bytes
    stream: bytes = b""
    steps: int = 0
    previous: bytes = b""

    def request(self):
        return pack("<H", self.steps) + field(self.previous) + field(self.wire) + field(self.stream)

    def answer(self, stats):
        table = Table()
        if self.previous:
            if table.build(self.previous, Counter())[1]:
                raise ValueError("invalid warmup")
            stats["reuse"] += 1
        used, error = table.build(self.wire, stats)
        response = bytearray(number(used) + field(error.encode()) + table.snapshot())
        if not error:
            response += table.decode(self.stream, self.steps, stats)
        if self.previous:
            response += table.snapshot(copied=True)
            if not error:
                response += table.decode(self.stream, self.steps, stats)
            response += Table().snapshot()
        return response


def small():
    yield Case(raw([1, 0, 2], 15), b"\x37\x16", 43)
    yield Case(raw([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), bytes(range(72)), 164, description(254))
    yield Case(raw([3, 1, 0]), previous=description(255))
    yield Case(b"\x00\x02")
    yield Case(compressed(5, [16, 16], b"\x00"))
    yield Case(compressed(5, [32], b"\x80"))
    for n in range(252, 260):
        yield Case(description(n), b"\x00\x80\x1f\x48", 13, raw([1]))


def tree(rng, width):
    # Split leaves without revisiting any decoder arithmetic. Omit one
    # positive leaf and leave gaps in the alphabet.
    leaves = [width, width]
    for _ in range(rng.randrange(110)):
        can_split = [i for i, weight in enumerate(leaves) if weight > 1]
        if not can_split:
            break
        i = rng.choice(can_split)
        leaves[i:i + 1] = [leaves[i] - 1] * 2
    del leaves[rng.randrange(len(leaves))]
    leaves += [0] * rng.randrange(129 - len(leaves))
    rng.shuffle(leaves)
    return raw(leaves, rng.randrange(16))


def cases():
    yield from small()
    rng = random.Random(0x0008c011)
    prior = description(257)
    for width in range(1, 12):
        wire = raw(range(1, width + 1))
        # Exercise every initial table position with the same codebook.
        for pos in range(1 << width):
            yield Case(wire, (pos << (16 - width)).to_bytes(2, "little"), 2)
        for n in range(24):
            wire = tree(rng, width)
            yield Case(wire + b"\xb4\xf1", rng.randbytes(n * 13), 187, prior)
            yield Case(wire[:-1], previous=prior)
    for n in range(1, 129):
        for fill in (0, 11, 15):
            yield Case(raw([fill] * n, 13), previous=prior)
    for h in range(256):
        yield Case(bytes([h]))
        yield Case(bytes([h]) + rng.randbytes(132), previous=prior)
    yield Case(b"", previous=prior)
    yield Case(b"\x00" + description(255)[1:])
    for log in (5, 6):
        n = 1 << log
        for probs in ([0, n], [-1] * n, [n // 2] * 2, [0, n - 1, -1], [0] * 256 + [n]):
            for payload in (b"", b"\xff\x00", *(bytes([1 << i]) for i in range(8))):
                yield Case(compressed(log, probs, payload), previous=prior)
        for _ in range(128):
            probs = [0] * rng.randrange(2, 18)
            for _ in range(n):
                probs[rng.randrange(len(probs))] += 1
            probs = [p if p != 1 or rng.randrange(2) else -1 for p in probs]
            while probs[-1] == 0:
                probs.pop()
            wire = compressed(log, probs, rng.randbytes(rng.randrange(69)))
            yield Case(wire, rng.randbytes(24), 87, prior)
    for total in range(252, 260):
        src = description(total)
        for size in range(len(src)):
            yield Case(src[:size], previous=prior)
            yield Case(bytes([size]) + src[1:], previous=prior)
