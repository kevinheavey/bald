"""RFC 1951 fixture oracle. Track block ends, Huffman alphabets and physical match writes."""
from dataclasses import dataclass

from inflate_match_cases import DISTANCES, LENGTHS
import inflate_writer_cases as writer

ORDER = (16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15)
FIXED = (8,) * 144 + (9,) * 112 + (7,) * 24 + (8,) * 8
DIST = (5,) * 32


class Bits:
    def __init__(self, data):
        self.data = data
        self.pos = 0

    def read(self, n):
        if not 0 <= n <= 16 or self.pos + n > 8 * len(self.data):
            raise ValueError("short DEFLATE field")
        i, r = divmod(self.pos, 8)
        self.pos += n
        return int.from_bytes(self.data[i:i + 3], "little") >> r & ((1 << n) - 1)


class Alphabet:
    """Canonical codebook, independent of the decoder's lookup tables."""

    def __init__(self, lengths, *, meta=False):
        width = max(lengths, default=0)
        if width > (7 if meta else 15) or min(lengths, default=0) < 0:
            raise ValueError("bad code width")
        code = 0
        self.words = []
        for bits in range(1, width + 1):
            code *= 2
            group = {}
            for symbol, n in enumerate(lengths):
                if n == bits:
                    group[code] = symbol
                    code += 1
            if code > 1 << bits:
                raise ValueError("oversubscribed tree")
            self.words.append(group)
        if code != 1 << width and (meta or width > 1):
            raise ValueError("incomplete tree")

    def symbol(self, reader):
        code = 0
        for group in self.words:
            code = 2 * code + reader.read(1)
            if code in group:
                return group[code]
        raise ValueError("unassigned code")


def lengths(reader):
    n = 257 + reader.read(5)
    m = 1 + reader.read(5)
    last = 4 + reader.read(4)
    if n > 286 or m > 30:
        raise ValueError("too many codes")
    meta = [0] * 19
    for symbol in ORDER[:last]:
        meta[symbol] = reader.read(3)
    alpha = Alphabet(meta, meta=True)
    values = []
    while len(values) < n + m:
        code = alpha.symbol(reader)
        if code < 16:
            values.append(code)
        elif code == 16:
            if not values:
                raise ValueError("missing repeated code")
            values += [values[-1]] * (3 + reader.read(2))
        elif code == 17:
            values += [0] * (3 + reader.read(3))
        else:
            values += [0] * (11 + reader.read(7))
    if len(values) != n + m or not values[256]:
        raise ValueError("bad code lengths or missing end marker")
    return tuple(meta), tuple(values[:n]), tuple(values[n:])


@dataclass(frozen=True)
class Block:
    start: int
    end: int
    kind: int
    produced: int
    meta: tuple
    literal: tuple
    distance: tuple


def compressed(reader, out, p, literal, distance, counts):
    lit = Alphabet(literal)
    dist = Alphabet(distance)
    while True:
        item = lit.symbol(reader)
        if item < 256:
            if p == len(out):
                raise ValueError("literal outside output")
            out[p] = item
            p += 1
        elif item == 256:
            return p
        else:
            i = item - 257
            if i >= len(LENGTHS):
                raise ValueError("reserved length")
            n = LENGTHS[i] + reader.read(0 if item == 285 else max(0, i // 4 - 1))
            j = dist.symbol(reader)
            if j >= len(DISTANCES):
                raise ValueError("reserved distance")
            back = DISTANCES[j] + reader.read(max(0, j // 2 - 1))
            p = writer.apply(out, p, b"", writer.MATCH, writer.AVX2, back, n, counts)
            counts["matches"] += 1


def walk(data, storage, counts):
    """Inspect a single raw member with initialized storage and no prior history.
    The logical cursor moves by the declared match length even when the
    implementation writes a full 32-byte stripe in the available slack.
    """
    reader = Bits(data)
    blocks = []
    p = 0
    while True:
        start = reader.pos
        final = reader.read(1)
        kind = reader.read(2)
        meta = literal = distance = ()
        if kind == 0:
            reader.read(-reader.pos % 8)
            n = reader.read(16)
            if reader.read(16) != n ^ 65535:
                raise ValueError("bad stored length")
            i = reader.pos // 8
            if i + n > len(data) or p + n > len(storage):
                raise ValueError("short stored block")
            storage[p:p + n] = data[i:i + n]
            reader.pos += 8 * n
            p += n
        elif kind in (1, 2):
            if kind == 1:
                literal, distance = FIXED, DIST
            else:
                meta, literal, distance = lengths(reader)
            p = compressed(reader, storage, p, literal, distance, counts)
        else:
            raise ValueError("reserved block type")
        counts[f"block.{kind}"] += 1
        blocks.append(Block(start, reader.pos, kind, p, meta, literal, distance))
        if final:
            return blocks
