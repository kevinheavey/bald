"""Independent sequence headers, table state and reverse symbol decoding."""
from collections import Counter
from dataclasses import dataclass
from itertools import product
import random
from struct import pack

import ruzstd_fse_cases as fse
from ruzstd_fse_cases import field, number

# Order on the wire for tables and initial states is LL, OF, ML.
MAX_LOG = (9, 8, 9)
MAX_CODE = (35, 31, 52)
DEFAULTS = (
    (6, [4, 3] + [2] * 11 + [1] * 3 + [2] * 9 + [3, 2] + [1] * 5 + [-1] * 4),
    (5, [1] * 6 + [2] * 3 + [1] * 15 + [-1] * 5),
    (6, [1, 4, 3] + [2] * 6 + [1] * 37 + [-1] * 7),
)


def lengths(first, widths):
    bases = []
    for width in widths:
        bases.append((first, width))
        first += 1 << width
    return bases


# Compute successive adjacent ranges, independently of the match arms.
LL = lengths(0, [0] * 16 + [1] * 4 + [2, 2, 3, 3, 4] + list(range(6, 17)))
ML = lengths(3, [0] * 32 + [1] * 4 + [2, 2, 3, 3, 4, 4, 5] + list(range(7, 17)))


def header(n, modes):
    if not 0 <= n <= 98047:
        raise ValueError(n)
    if n == 0:
        return b"\0"
    if n < 128:
        return bytes([n, modes])
    if n < 0x7f00:
        return bytes([128 + n // 256, n % 256, modes])
    return pack("<BHB", 255, n - 0x7f00, modes)


@dataclass(frozen=True)
class Case:
    header: bytes
    source: bytes = b""
    op: int = 1

    def request(self):
        return bytes([self.op]) + field(self.header) + field(self.source)


class Table:
    def __init__(self):
        self.rle = None
        self.log = 0
        self.probs = []
        self.rows = []

    def snapshot(self):
        return bytes([255 if self.rle is None else self.rle]) + fse.table(self.log, self.probs, self.rows)

    def update(self, i, mode, source, stats):
        stats[("default", "rle", "fse", "repeat")[mode]] += 1
        if mode == 3:
            return 0, ""
        if mode == 1:
            if not source:
                return 0, "MissingByteForRle" + ("Ll", "Of", "Ml")[i] + "Table"
            if source[0] > MAX_CODE[i]:
                # All three oversized values select the same upstream error.
                return 0, "MissingByteForRleMlTable"
            self.rle = source[0]
            return 1, ""
        used = 0
        if mode == 2:
            self.log, self.probs, used, error = fse.parse(source, MAX_LOG[i], MAX_CODE[i], stats)
            if error:
                if self.log > MAX_LOG[i]:
                    issue = f"AccLogTooBig {{ got: {self.log}, max: {MAX_LOG[i]} }}"
                elif error == fse.too_many(len(self.probs)):
                    issue = f"TooManySymbols {{ got: {len(self.probs)} }}"
                elif error.startswith("NotEnoughRemainingBits "):
                    issue = f"GetBitsError({error})"
                else:
                    raise ValueError(error)
                return 0, f"FSETableError({issue})"
        else:
            self.log, self.probs = DEFAULTS[i]
        self.rows = list(fse.spread(self.log, self.probs))
        self.rle = None
        return used, ""


class Session:
    def __init__(self):
        self.count = 0
        self.modes = None
        self.tables = [Table() for _ in range(3)]
        self.sequences = [(777, 888, 999)]

    def parse(self, raw):
        def short(need):
            return 0, f"NotEnoughBytes {{ need_at_least: {need}, got: {len(raw)} }}"

        if not raw:
            return short(1)
        a = raw[0]
        if a == 0:
            self.count = 0
            return 1, ""
        if a == 255:
            if len(raw) < 4:
                return short(4)
            self.count = 0x7f00 + int.from_bytes(raw[1:3], "little")
            used = 4
        else:
            if len(raw) < 2:
                return short(2)
            if a < 128:
                self.count = a
                used = 2
            else:
                self.count = int.from_bytes(raw[:2], "big") - 32768
                if self.count == 0:
                    return 2, ""
                if len(raw) < 3:
                    return short(3)
                used = 3
        self.modes = raw[used - 1] & 252
        return used, ""

    def decode(self, source, stats):
        if self.modes is None:
            return "MissingCompressionMode"
        for i, tab in enumerate(self.tables):
            n, error = tab.update(i, self.modes >> (6 - 2 * i) & 3, source, stats)
            if error:
                return error
            source = source[n:]
        if not source or not source[-1]:
            return "ExtraPadding { skipped_bits: 9 }"
        return self.symbols(int.from_bytes(source, "little"), stats)

    def symbols(self, bits, stats):
        left = bits.bit_length() - 1

        def read(n):
            nonlocal left
            left -= n
            if left + n <= 0:
                return 0
            return (bits >> left if left >= 0 else bits << -left) % (1 << n)

        states = []
        for t in self.tables:
            if t.rle is not None:
                states.append((t.rle, 0, 0))
            elif not t.log:
                return "FSEDecoderError(TableIsUninitialized)"
            else:
                states.append(t.rows[read(t.log)])
        self.sequences.clear()
        stats["mixed" if any(t.rle is not None for t in self.tables) else "all_fse"] += 1
        for i in range(self.count):
            ll, of, ml = (s[0] for s in states)
            l, a = LL[ll]
            m, b = ML[ml]
            stats[f"triple{a + b + of}"] += 1
            # Extra bits are OF, ML, LL. Subsequent states are LL, ML, OF.
            offset = (1 << of) + read(of)
            match = m + read(b)
            literal = l + read(a)
            self.sequences.append((literal, match, offset))
            if i + 1 < self.count:
                for j in (0, 2, 1):
                    if self.tables[j].rle is None:
                        _, width, base = states[j]
                        states[j] = self.tables[j].rows[base + read(width)]
            if left < 0:
                return "NotEnoughBytesForNumSequences"
        return f"ExtraBits {{ bits_remaining: {left} }}" if left else ""

    def answer(self, case, stats):
        n, error = self.parse(case.header)
        ans = bytes([n]) + field(error.encode()) + pack("<IB", self.count, self.modes if self.modes is not None else 255)
        if error or not case.op:
            stats["short_header" if error else "parsed"] += 1
            return ans
        if case.op == 2:
            self.modes = None
        if case.op == 3:
            stats["copied"] += 1
        error = self.decode(case.source, stats)
        stats["rejected" if error else "decoded"] += 1
        stats["sequences"] += len(self.sequences)
        return (ans + field(error.encode()) + b"".join(t.snapshot() for t in self.tables)
                + number(len(self.sequences)) + b"".join(pack("<III", *s) for s in self.sequences))


def data(sessions):
    request, answer, stats = bytearray(), bytearray(), Counter()
    for cases in sessions:
        current = Session()
        stats["sessions"] += 1
        request += pack("<H", len(cases))
        for case in cases:
            stats["cases"] += 1
            request += case.request()
            answer += current.answer(case, stats)
    return bytes(request), bytes(answer), stats


def packed(bits):
    return bits.to_bytes((bits.bit_length() + 7) // 8, "little")


def repeat(n, codes, *, high=False, op=1):
    ll, of, ml = codes
    width = LL[ll][1] + of + ML[ml][1]
    mask = 1 << (width * n)
    return Case(header(n, 0x54), bytes(codes) + packed(2 * mask - 1 if high else mask), op)


def description(log, probs):
    raw, n = fse.encode(log, probs)
    return raw[:(n + 7) // 8]


def profile(i):
    return 5, [12, 7, 9, 1] + [0] * (MAX_CODE[i] - 6) + [-1] * 3


def generated(modes, n, rng):
    """Generate one complete bit string. Follow FSE transitions while choosing fields."""
    bits = 1

    def send(width):
        nonlocal bits
        value = rng.getrandbits(width)
        bits = (bits << width) + value
        return value

    body, tables, states = bytearray(), [], []
    for i in range(3):
        mode = modes >> (6 - 2 * i) & 3
        if mode == 1:
            sym = rng.randint(0, MAX_CODE[i])
            body.append(sym)
            tables.append([])
            states.append((sym, 0, 0))
        else:
            log, probs = profile(i) if mode == 2 else DEFAULTS[i]
            if mode == 2:
                body += description(log, probs)
            rows = list(fse.spread(log, probs))
            tables.append(rows)
            states.append(rows[send(log)])
    for pos in range(n):
        ll, of, ml = (x[0] for x in states)
        send(of)
        send(ML[ml][1])
        send(LL[ll][1])
        if pos + 1 < n:
            for i in (0, 2, 1):
                if tables[i]:
                    _, width, base = states[i]
                    states[i] = tables[i][base + send(width)]
    return Case(header(n, modes), bytes(body) + packed(bits))


def boundary(width, rle):
    if width not in (56, 57, 63):
        raise ValueError(width)
    symbols = (35, width - 32, 52)
    if rle:
        return repeat(1, symbols, high=True)
    bits, tables, modes = 1, bytearray(), 0
    for i, symbol in enumerate(symbols):
        log, probs = DEFAULTS[i]
        if i == 1 and width == 63:
            modes = 0x20
            probs = [0] * symbol + [1 << log]
            tables += description(log, probs)
        rows = list(fse.spread(log, probs))
        bits = (bits << log) + next(i for i, row in enumerate(rows) if row[0] == symbol)
    return Case(header(1, modes), bytes(tables) + packed((bits + 1) * (1 << width) - 1))


def simple():
    rng = random.Random(98047)
    yield [Case(b"\x81\x00"), Case(b"\x80\x00", op=0), Case(b"\0", op=0)]
    yield [Case(header(1, 252), b"\1"), Case(header(1, 0), op=2)]
    yield [repeat(1, (35, 24, 52), high=True), repeat(1, (35, 25, 52)),
           Case(header(3, 252), b"\x01", 3), repeat(1, (35, 31, 52), high=True)]
    yield [generated(0, 7, rng), generated(0xfc, 2, rng), generated(0xa8, 11, rng)]
    yield [repeat(2, (3, 0, 1)), Case(header(5, 252), b"\x01", 3), Case(header(1, 0x54), b"\x24")]


def cases():
    yield from simple()
    for width, rle in product((56, 57, 63), (False, True)):
        yield [boundary(width, rle)]
    rng = random.Random(88122)
    # Exercise every first byte after a successful header, including
    # successful zero-count forms and the partial assignment before mode.
    for b in range(256):
        raw = bytes([b]) + rng.randbytes(6)
        yield [Case(header(176, 0xbc), op=0)] + [Case(raw[:i], op=0) for i in range(6)]
    for n in (0, 1, 127, 128, 255, 256, 0x7eff, 0x7f00, 0x7f01, 98047):
        yield [Case(header(n, 0xfc), op=0), Case(b"\x80\0", op=0)]
        if n:
            yield [repeat(n, (3, 0, 1))]
    # Every legal and illegal literal, offset and match RLE code.
    for column in range(3):
        for value in range(256):
            codes = [3, 0, 4]
            codes[column] = value
            if value <= MAX_CODE[column]:
                yield [repeat(3, codes), repeat(2, codes, high=True)]
            else:
                yield [Case(header(2, 0x54), bytes(codes) + b"\1")]
    # Cross the exact 56/57 split and include the highest legal 63-bit triple.
    for width in range(32, 64):
        for n in (1, 7):
            values = (35, width - 32, 52)
            high = repeat(n, values, high=True)
            yield [high, Case(high.header, high.source[:-1]), Case(high.header, high.source + b"\x01")]
    for mode in range(256):
        # Predefine every table first. Repeats now have an initialized
        # decoder. A subsequent scratch copy must retain every choice.
        case = generated(mode, 13, rng)
        yield [generated(0, 3, rng), case, Case(header(13, 252), case.source, 3)]
        for suffix in (b"", b"\0", b"\1"):
            yield [Case(header(1, mode), suffix)]
    for mode in (0, 4, 16, 64, 84, 168, 0x64):
        sample = generated(mode, 37, rng)
        for stop in range(len(sample.source) + 1):
            yield [Case(sample.header, sample.source[:stop])]
    for i in range(3):
        for log in range(5, MAX_LOG[i] + 1):
            for counts in fse.samples(rng, log):
                src = description(log, counts)
                start = i * b"\x01" + src
                mode = 0x54 + (1 << (6 - 2 * i))
                yield [generated(0, 2, rng), Case(header(2, mode), start + b"\x80\x01\x13")]
    for _ in range(1000):
        mode = rng.randrange(256)
        yield [Case(header(rng.randint(1, 26), mode), rng.randbytes(rng.randrange(100)))]
