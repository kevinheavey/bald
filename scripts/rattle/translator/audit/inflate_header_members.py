"""Construct valid and invalid dynamic blocks with chosen repeat and lookup operations."""
from functools import lru_cache
from random import Random
import zlib

from deflate_wire import Alphabet, ORDER
import inflate_header_cases as cases
from inflate_match_cases import DISTANCES, LENGTHS
from inflate_table_cases import TIGHT_META, TIGHT_LIT, TIGHT_DIST


@lru_cache(maxsize=128)
def words(lengths):
    alpha = Alphabet(lengths)
    return {symbol: (word, i) for i, level in enumerate(alpha.words, 1) for word, symbol in level.items()}


class Writer:
    def __init__(self, nlen, ndist, ncode):
        self.value = 0
        self.n = 0
        self.put(5, 3)
        self.put(nlen - 257, 5)
        self.put(ndist - 1, 5)
        self.put(ncode - 4, 4)

    def put(self, val, n):
        if not 0 <= val < 1 << n:
            raise ValueError("out of range")
        self.value |= val << self.n
        self.n += n

    def symbol(self, index, lengths):
        word, n = words(lengths)[index]
        self.put(int(f"{word:0{n}b}"[::-1], 2), n)

    def build(self):
        return self.value.to_bytes((self.n + 7) // 8, "little")


def rle(values):
    i = 0
    while i < len(values):
        n = i + 1
        while n < len(values) and values[n] == values[i]:
            n += 1
        left = n - i
        if not values[i] and left >= 11:
            k = min(left, 138)
            yield 18, k - 11
        elif not values[i] and left >= 3:
            k = min(left, 10)
            yield 17, k - 3
        elif i and values[i] == values[i - 1] and left >= 3:
            k = min(left, 6)
            yield 16, k - 3
        else:
            k = 1
            yield values[i], 0
        i += k


def header(literal, distance, *, alphabet=TIGHT_META, operations=None, compact=False):
    ncode = max([4] + [i for i, symbol in enumerate(ORDER, 1) if alphabet[symbol]])
    out = Writer(len(literal), len(distance), ncode)
    for symbol in ORDER[:ncode]:
        out.put(alphabet[symbol], 3)
    if operations is None:
        seq = literal + distance
        operations = rle(seq) if compact else ((x, 0) for x in seq)
    for symbol, n in operations:
        out.symbol(symbol, alphabet)
        out.put(n, {16: 2, 17: 3, 18: 7}.get(symbol, 0))
    return out


def maximum(compact):
    seed_size = 32768
    # Reach both space limits in one block. Exercise every literal and
    # every legal length and distance, including both ends of extra fields.
    w = header(TIGHT_LIT, TIGHT_DIST, compact=compact)
    seed = Random(1).randbytes(seed_size)
    data = bytearray(seed)
    for symbol in range(256):
        w.symbol(symbol, TIGHT_LIT)
        data.append(symbol)
    for j, back in enumerate(DISTANCES):
        for high in (False, True):
            i = j % 29
            w.symbol(i + 257, TIGHT_LIT)
            width = 0 if i == 28 else max(0, i // 4 - 1)
            ext = ((1 << width) - 1) if high else 0
            w.put(ext, width)
            w.symbol(j, TIGHT_DIST)
            width = max(0, j // 2 - 1)
            extra = ((1 << width) - 1) if high else 0
            w.put(extra, width)
            for _ in range(LENGTHS[i] + ext):
                data.append(data[-back - extra])
    w.symbol(256, TIGHT_LIT)
    return cases.Member("max-rle" if compact else "max", w.build(), bytes(data[seed_size:]), seed)


def simple():
    for dist in ((0,), (1,)):
        lit = (0,) * 256 + (1,)
        w = header(lit, dist, compact=True)
        w.symbol(256, lit)
        yield cases.Member("singleton", w.build(), b"")
    lit = (0,) * 65 + (1,) + (0,) * 190 + (1,)
    for i in range(3, 11):
        # Extra unused distance entries allow the full range for code 17.
        dist = (0,) * i
        w = header(lit, dist, compact=True)
        for _ in range(i):
            w.symbol(65, lit)
        w.symbol(256, lit)
        yield cases.Member(f"zeros-{i}", w.build(), b"A" * i)
    # Only lengths 0 and 1 are used so the permuted metadata stops early.
    w = header(lit, (0,), alphabet=(1, 1) + (0,) * 17)
    w.symbol(65, lit)
    w.symbol(256, lit)
    yield cases.Member("minimal-meta", w.build(), b"A")


def invalid():
    for n, d in ((287, 1), (288, 32), (257, 31), (286, 32)):
        yield cases.Member(f"shape-{n}-{d}", Writer(n, d, 4).build(), b"", message=cases.COUNTS)
    lit = (0,) * 256 + (1,)
    for name, widths in (("over", (1, 1, 1, 0)), ("short", (2, 2, 0, 0)), ("one", (0, 0, 1, 0))):
        w = Writer(257, 1, 4)
        for each in widths:
            w.put(each, 3)
        yield cases.Member(name, w.build(), b"", message=cases.ALPHABET)
    w = Writer(257, 1, 4)
    w.put(0, 12 + 258)
    yield cases.Member("empty-metadata", w.build(), b"", message=cases.EOB)
    for sym, extra in ((16, 0), (16, 3), (17, 0), (17, 7), (18, 0), (18, 127)):
        w = header(lit, (0,), operations=[(18, 127), (18, 107), (sym, extra)])
        yield cases.Member(f"repeat-{sym}-{extra}", w.build(), b"", message=cases.REPEAT)
    w = header(lit, (0,), operations=[(16, 3)])
    yield cases.Member("repeat-first", w.build(), b"", message=cases.REPEAT)
    for name, literal, dist, error in (
        ("no-eob", (1, 1) + (0,) * 255, (0,), cases.EOB),
        ("many-lens", (1, 1) + (0,) * 254 + (1,), (1,), cases.LENS),
        ("few-lens", (2,) + (0,) * 255 + (2,), (0,), cases.LENS),
        ("many-dist", lit, (1, 1, 1), cases.DISTS),
        ("few-dist", lit, (2, 2), cases.DISTS),
    ):
        w = header(literal, dist, compact=True)
        yield cases.Member(name, w.build(), b"", message=error)


def generated():
    data = (bytes(range(251)) * 167, b".symtab\0.debug_line\0" * 1300, b"x" * 262144)
    for i, plain in enumerate(data):
        for strategy in (zlib.Z_DEFAULT_STRATEGY, zlib.Z_RLE, zlib.Z_HUFFMAN_ONLY):
            obj = zlib.compressobj(6, zlib.DEFLATED, -15, 8, strategy)
            frame = obj.compress(plain) + obj.flush()
            if frame[0] & 7 == 5:
                yield cases.Member(f"zlib-{i}-{strategy}", frame, plain)


def runs():
    # Each possible repeat with one previous zero, then a complete
    # literal tree and empty distance alphabet.
    full = (0,) * 256 + (1,)
    for sym, width in ((16, 2), (17, 3), (18, 7)):
        for extra in range(1 << width):
            count = extra + (11 if sym == 18 else 3)
            tail = full[1 + count:] + (0,)
            ops = [(0, 0), (sym, extra), *rle(tail)]
            w = header(full, (0,), operations=ops)
            w.symbol(256, full)
            yield cases.Member(f"run-{sym}-{count}", w.build(), b"")

    # The repeat of a nonzero value crosses the literal/distance
    # partition. Neither alphabet can be verified on its own until the
    # operation has finished.
    for high in range(4):
        lit = (0,) * 253 + (2,) * 4
        dist = (2,) * 4
        start = len(lit) - (1 + high // 2)
        end = start + high + 3
        ops = [*rle(lit[:start]), (16, high), *rle((lit + dist)[end:])]
        w = header(lit, dist, operations=ops)
        w.symbol(256, lit)
        yield cases.Member(f"across-{high}", w.build(), b"")


def alphabets():
    # ncode=4 can only represent zero lengths and repeats, so the
    # block has no EOB code. The rest admit a complete eight-bit tree.
    lit = (0,) + (8,) * 256
    for n in range(5, 20):
        alpha = [0] * 19
        alpha[0] = 1
        alpha[8] = alpha[ORDER[n - 1]] = 1 if n == 5 else 2
        w = header(lit, (0,), alphabet=tuple(alpha))
        w.symbol(256, lit)
        yield cases.Member(f"orders-{n}", w.build(), b"")
    # Put the actually used symbols at both extremes of the range of
    # root widths. Include a one-bit short code with no more input.
    lit = (0,) * 256 + (1,)
    for width in range(2, 8):
        alpha = [width] * 2 + list(range(1, width)) + [0] * (18 - width)
        w = header(lit, (0,), alphabet=tuple(alpha))
        w.symbol(256, lit)
        yield cases.Member(f"width-{width}", w.build(), b"")
