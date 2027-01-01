"""Independent prefix expansion and scratch-space oracles for zlib-rs Huffman tables."""
from collections import Counter, defaultdict
from dataclasses import dataclass
from random import Random
from struct import pack, Struct
import zlib

import deflate_cases
import deflate_wire as wire
from inflate_match_cases import DISTANCES, LENGTHS

META, LIT, DIST, LENFIX, DISTFIX = range(5)
OK, SHORT, INVALID = 0, 1, -1
ROOT = (7, 10, 9, 9, 5)
LIMIT = (19, 286, 30)
CELL = Struct("<BBH")
CANARY = (225, 50, 0xabbc)
PAD = 0x4567
BAD = (64, 1, 0)
TIGHT_LIT = (1, 2, 3) + (11,) * 236 + (12,) * 35 + (13,) * 9 + (14, 15, 15)
TIGHT_DIST = tuple(range(1, 7)) + (10,) * 12 + (11,) * 7 + (12, 13, 14, 15, 15)
TIGHT_META = (4,) * 13 + (5,) * 6


@dataclass(frozen=True)
class Case:
    kind: int
    lengths: tuple
    bits: int

    def request(self):
        if (self.kind not in range(5) or not 0 <= self.bits <= 255
                or len(self.lengths) > (19, 288, 32, 0, 0)[self.kind]
                or any(not 0 <= x <= (7 if self.kind == META else 15) for x in self.lengths)):
            raise ValueError("invalid codebook fixture")
        return pack("<BBH", self.kind, self.bits, len(self.lengths)) + bytes(self.lengths)


@dataclass
class Table:
    capacity: int
    cells: list
    work: list
    status: int = OK
    root: int = 0
    used: int = 0

    def encode(self):
        header = pack("<bBH", self.status, self.root, self.used)
        return header + b"".join(CELL.pack(*c) for c in self.cells) + pack("<288H", *self.work)


def reverse(word, n):
    return int(f"{word:0{n}b}"[::-1], 2)


def entry(kind, symbol, width):
    if kind == META or (kind in (LIT, LENFIX) and symbol < 256):
        return 0, width, symbol
    if kind in (DIST, DISTFIX):
        if symbol >= 30:
            return 64, width, 0
        return 16 + max(0, symbol // 2 - 1), width, DISTANCES[symbol]
    if symbol == 256:
        return 96, width, 0
    if symbol > 285:
        # Original fixed lengths normalize the reserved operations.
        return (64 if kind == LENFIX else (77, 202)[symbol - 286]), width, 0
    i = symbol - 257
    return 16 + (0 if symbol == 285 else max(0, i // 4 - 1)), width, LENGTHS[i]


def assign(cells, base, size, value, width, leaf):
    # Codes are assigned most significant bit first. The decoder's word
    # is little-endian, so all suffix choices differ by 2 ** width.
    for i in range(reverse(value, width), size, 1 << width):
        if cells[base + i] != CANARY:
            raise ValueError("overlapping table writes")
        cells[base + i] = leaf


def oracle(case, stats):
    """Group canonical words by the first root bits, then expand each prefix independently."""
    kind = case.kind
    seq = {LENFIX: wire.FIXED, DISTFIX: wire.DIST}.get(kind, case.lengths)
    capacity = 592 if kind == DIST else 1332
    cells, work = [CANARY] * capacity, [PAD] * 288
    table = Table(capacity, cells, work)
    used = [i for i, k in enumerate(seq) if k]
    if not used:
        cells[:2] = [BAD, BAD]
        table.root, table.used = 1, 2
        stats["empty"] += 1
        return table
    try:
        codes = wire.Alphabet(seq, meta=kind == META)
    except ValueError as err:
        if str(err) not in ("oversubscribed tree", "incomplete tree"):
            raise
        stats[str(err)] += 1
        table.status = INVALID
        return table
    if kind in (META, LIT, DIST):
        work[:len(used)] = sorted(used, key=seq.__getitem__)
    bits = ROOT[kind] if kind in (LENFIX, DISTFIX) else case.bits
    root = max(min(seq[i] for i in used), min(max(seq), bits))
    size = 1 << root
    if size > capacity:
        stats["root_limit"] += 1
        table.status = SHORT
        return table
    groups = defaultdict(list)
    for length, group in enumerate(codes.words, 1):
        for code, symbol in group.items():
            if length <= root:
                assign(cells, 0, size, code, length, entry(kind, symbol, length))
            else:
                width = length - root
                groups[code >> width].append((code % (1 << width), width, symbol))
    if len(used) == 1:
        if size != 2 or cells[1] != CANARY:
            raise ValueError("unexpected incomplete tree")
        cells[1] = BAD
        stats["singleton"] += 1
    for prefix, words in sorted(groups.items()):
        width = max(w for _, w, _ in words)
        if size + (1 << width) > capacity:
            table.status = SHORT
            stats["child_limit"] += 1
            return table
        assign(cells, 0, 1 << root, prefix, root, (width, root, size))
        for code, n, symbol in words:
            assign(cells, size, 1 << width, code, n, entry(kind, symbol, n))
        stats["children"] += 1
        stats[f"child_width.{width}"] += 1
        size += 1 << width
    if CANARY in cells[:size]:
        raise ValueError("unexpected open prefix")
    table.root, table.used = root, size
    if size == capacity:
        stats[f"tight.{capacity}"] += 1
    return table


def histograms(depth, left, room):
    """All complete binary code length histograms under the metadata limits."""
    if left <= room:
        yield (depth,) * left
    if depth < 7:
        for here in range(max(0, left * 2 - room), left):
            for rest in histograms(depth + 1, (left - here) * 2, room - here):
                yield (depth,) * here + rest


def boundaries():
    yield Case(LENFIX, (), 0)
    yield Case(DISTFIX, (), 0)
    yield Case(LIT, wire.FIXED, 9)
    yield Case(DIST, wire.DIST, 5)
    for kind, seq in enumerate((TIGHT_META, TIGHT_LIT, TIGHT_DIST)):
        yield Case(kind, seq, ROOT[kind])
        yield Case(kind, (), ROOT[kind])
        yield Case(kind, (0,) * LIMIT[kind], ROOT[kind])
        for i in range(LIMIT[kind]):
            yield Case(kind, (0,) * i + (1,) + (0,) * (LIMIT[kind] - 1 - i), ROOT[kind])
        for d in range(1, (7 if kind == META else 15) + 1):
            comb = tuple(range(1, d)) + (d, d)
            yield Case(kind, comb[:-1], ROOT[kind])
            yield Case(kind, comb + (d,), ROOT[kind])
            for bits in (*range(16), 255):
                yield Case(kind, comb, bits)


def metadata():
    rng = Random(1012)
    for seq in histograms(1, 2, 19):
        values = list(seq) + [0] * (19 - len(seq))
        rng.shuffle(values)
        yield Case(META, tuple(values), 7)


def smaller_roots():
    # The normal request for the code-length alphabet is seven.
    # Check each smaller subtable construction against the same
    # shuffled symbols, including clamping a zero-width request.
    for case in metadata():
        for bits in range(ROOT[META]):
            yield Case(META, case.lengths, bits)


def trees(rounds=80):
    rng = Random(0xB17)
    for kind in (LIT, DIST):
        for _ in range(rounds):
            total = rng.randrange(2, LIMIT[kind] + 1)
            active = rng.randrange(2, total + 1)
            seq = [1, 1]
            for _ in range(2, active):
                i = rng.choice([j for j, n in enumerate(seq) if n < 15])
                seq[i] += 1
                seq.append(seq[i])
            seq.extend([0] * (total - active))
            rng.shuffle(seq)
            yield Case(kind, tuple(seq), ROOT[kind])
            yield Case(kind, tuple(seq), rng.randrange(16))
            i = next(i for i, n in enumerate(seq) if n)
            old = seq[i]
            seq[i] = 0
            yield Case(kind, tuple(seq), ROOT[kind])
            if old > 1:
                seq[i] = old - 1
                yield Case(kind, tuple(seq), ROOT[kind])


def members():
    seen = set()
    for data in deflate_cases.inputs():
        for strategy in (zlib.Z_DEFAULT_STRATEGY, zlib.Z_RLE, zlib.Z_HUFFMAN_ONLY):
            obj = zlib.compressobj(6, zlib.DEFLATED, -15, 8, strategy)
            frame = obj.compress(data) + obj.flush()
            buf = bytearray(len(data))
            for block in wire.walk(frame, buf, Counter()):
                if block.kind == 2:
                    for kind, seq in enumerate((block.meta, block.literal, block.distance)):
                        case = Case(kind, seq, ROOT[kind])
                        if case not in seen:
                            yield case
                            seen.add(case)
            if buf != data:
                raise ValueError("bad block")


def batch(cases):
    stats = Counter()
    data = bytearray()
    expected = bytearray()
    for case in cases:
        data += case.request()
        table = oracle(case, stats)
        expected += table.encode()
        stats["cases"] += 1
        stats[f"kind.{case.kind}"] += 1
        stats[f"status.{table.status}"] += 1
        if case.kind < 3 and case.bits == ROOT[case.kind] and len(case.lengths) <= LIMIT[case.kind]:
            stats["estimate"] += 1
    return data, expected, stats
