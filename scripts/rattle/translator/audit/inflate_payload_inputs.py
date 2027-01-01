"""Hand-built fixed, maximum-space, maximum-depth and degenerate payloads."""
from random import Random

from deflate_wire import DIST, FIXED
from inflate_header_cases import Member
from inflate_header_members import header, rle, words
from inflate_match_cases import DISTANCES
from inflate_payload_cases import Case, HISTORY, distance_extra, length_extra
from inflate_table_cases import TIGHT_LIT, TIGHT_DIST


def widths(n, symbols, bits):
    values = [0] * n
    for symbol, width in zip(symbols, bits, strict=True):
        values[symbol] = width
    return tuple(values)


# The two initial 10-bit literals consume 20 bits. Follow them with
# 15 + 5 bits for length and 15 + 13 for distance to need 68 in all.
DEEP_LIT = widths(286, [256, 285, 1, 0, 127, 128, 255, 257, *range(65, 73), 284],
                  [*range(1, 9), 10, 10, 10, *range(11, 16), 15])
DEEP_DIST = widths(30, [*range(14), 28, 29], [*range(1, 16), 15])


class Wire:
    def __init__(self):
        self.x = self.n = 0

    def put(self, val, n):
        if not 0 <= val < 1 << n:
            raise ValueError("invalid bits")
        self.x |= val << self.n
        self.n += n
        return self

    def symbol(self, seq, symbol):
        word, n = words(seq)[symbol]
        return self.put(int(f"{word:0{n}b}"[::-1], 2), n)

    def case(self, initial, size=15, history=0, room=260):
        # Mix in nonzero high bits to detect unmasked prime and lookahead.
        x = self.x | (int.from_bytes(HISTORY[:40], "little") << self.n)
        hold = x % (1 << initial) | (0x7f3571d3 << initial) % (1 << 32)
        return Case(initial, hold, ((x >> initial) % (1 << (8 * size))).to_bytes(size, "little"),
                    room, HISTORY[:history])

    def cuts(self, initial):
        n = max(0, (self.n - initial + 7) // 8)
        for k in range(n + 1):
            yield self.case(initial, k, room=0)


def token(l, d, literals, code, n, slot, k):
    w = Wire()
    for c in literals:
        w.symbol(l, c)
    w.symbol(l, code).put(n, length_extra(code)).symbol(d, slot)
    if slot < 30:
        w.put(k, distance_extra(slot))
    return w


def tests(l, d, seed):
    rng = Random(seed)
    for symbol in words(l):
        w = Wire().symbol(l, symbol)
        yield w.case(symbol % 8, history=31)
        yield from w.cuts(symbol % 8)
    # Cross the full literal/length and distance alphabets. Reach the
    # highest offset both exactly and with one byte less history.
    literals = [i for i in words(l) if i < 256 and l[i] <= 10]
    for code in sorted(c for c in words(l) if 257 <= c <= 285):
        for slot in words(d):
            i = code + slot
            n = rng.randrange(1 << length_extra(code))
            k = rng.randrange(1 << distance_extra(slot)) if slot < 30 else 0
            direct = [rng.choice(literals) for _ in range(i % 3)]
            w = token(l, d, direct, code, n, slot, k)
            dist = DISTANCES[slot] + k if slot < 30 else 1
            prefix = max(0, dist - len(direct))
            yield w.case(i % 8, 15 + i % 7, history=prefix)
            if prefix and i % 3 == 0:
                yield w.case(i % 8, history=prefix - 1)
            yield from token(l, d, (), code, n, slot, k).cuts(i % 8)
    for initial in range(8):
        for k in range(127):
            n = rng.randint(15, 32)
            noise = rng.randbytes(n)
            yield Case(initial, rng.getrandbits(32), noise, 260, HISTORY[:k])
            yield Case(initial, rng.getrandbits(32), noise[:k % 8], 0)


def edges():
    l, d = DEEP_LIT, DEEP_DIST
    for initial in range(8):
        for prefix in ((), (65,), (65, 66)):
            for symbol in (65, 72, 256):
                w = Wire()
                for c in (*prefix, symbol):
                    w.symbol(l, c)
                yield w.case(initial)
            for code in (257, 284, 285):
                for n in {0, (1 << length_extra(code)) - 1}:
                    for k in (0, 8191):
                        job = token(l, d, prefix, code, n, 29, k)
                        history = DISTANCES[29] + k - len(prefix)
                        yield job.case(initial, history=history)
                        yield job.case(initial, history=history - 1)
                        if not prefix:
                            yield from job.cuts(initial)


def degenerate():
    for i in range(8):
        for word in range(4):
            w = Wire().put(word, 2)
            yield w.case(i, history=1)
            yield from w.cuts(i)


def groups():
    yield "fixed", (), (), tests(FIXED, DIST, 92)
    yield "maximum-space", TIGHT_LIT, TIGHT_DIST, tests(TIGHT_LIT, TIGHT_DIST, 94)
    yield "maximum-depth", DEEP_LIT, DEEP_DIST, tests(DEEP_LIT, DEEP_DIST, 95)
    yield "extremes", DEEP_LIT, DEEP_DIST, edges()
    yield "singleton", (0,) * 256 + (1,), (0,), degenerate()
    yield "no-distance", (0,) * 256 + (1, 1), (0,), degenerate()
    yield "one-distance", (0,) * 256 + (1, 1), (1,), degenerate()


def cached_pair(code):
    # Two initial 10-bit literals and a full 28-bit distance. Depending
    # on the first length code, the reader consumes 56 or 50 bits.
    a = token(DEEP_LIT, DEEP_DIST, (65, 66), code, 0, 29, 8191)
    b = token(DEEP_LIT, DEEP_DIST, (66, 65), 284, 31, 29, 8191)
    if (a.n, b.n) != (56 if code == 257 else 50, 68):
        raise ValueError("unexpected header widths")
    a.put(b.x, b.n)
    return a.symbol(DEEP_LIT, 256)


def members():
    # Split the code-length run at different points to move the DATA
    # start to every possible bit position without changing either tree.
    # The match starts 32 KiB back in the stored block.
    all_bits = DEEP_LIT + DEEP_DIST
    seed = HISTORY[:-2]
    for k in range(8):
        operations = [(c, 0) for c in all_bits[:3]] + [(16, 0)] * k
        if any(all_bits[2:3 + 3 * k]):
            raise ValueError("expected a run of zero widths")
        operations += list(rle(all_bits[3 + 3 * k:]))
        w = header(DEEP_LIT, DEEP_DIST, operations=operations)
        n = (-w.n) % 8
        payload = token(DEEP_LIT, DEEP_DIST, (65, 66), 284, 31, 29, 8191)
        w.put(payload.x, payload.n)
        w.symbol(256, DEEP_LIT)
        yield Member(f"68-bits-{n}", w.build(), b"AB" + seed[:258], seed)
        for code, size in ((257, 3), (285, 258)):
            v = header(DEEP_LIT, DEEP_DIST, operations=operations)
            q = cached_pair(code)
            v.put(q.x, q.n)
            data = b"AB" + seed[:size] + b"BA" + seed[size + 2:size + 260]
            yield Member(f"cached-{size}-{n}", v.build(), data, seed)
