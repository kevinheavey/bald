"""Generate FSE distributions and predict table entries and decoder transitions independently."""
from collections import Counter
from dataclasses import dataclass
from hashlib import sha256
import random
import struct


def number(n):
    return struct.pack("<I", n)


def field(raw):
    return number(len(raw)) + raw


def signed(probs):
    return struct.pack(f"<{len(probs)}i", *probs)


def encode(log, probs):
    """Write normalized counts and zero runs in the Zstd low-bit-first format."""
    if not 5 <= log <= 9:
        raise ValueError(log)
    bits = log - 5
    at = 4
    left = 1 << log
    i = 0
    while i < len(probs):
        p = probs[i]
        i += 1
        if not left or not -1 <= p <= left:
            raise ValueError("bad probability")
        n = (left + 1).bit_length()
        cut = (1 << n) - left - 2
        value = p + 1
        bits |= (value + cut if value >= 1 << (n - 1) else value) << at
        at += n - (value < cut)
        left -= abs(p)
        if not p:
            start = i
            while i < len(probs) and not probs[i]:
                i += 1
            full, tail = divmod(i - start, 3)
            bits |= ((1 << (2 * full)) - 1 | tail << (2 * full)) << at
            at += 2 * (full + 1)
    if left:
        raise ValueError("incomplete distribution")
    # The reader can inspect one more bit than it consumes.
    raw = bits.to_bytes((at + 7) // 8, "little")
    return raw + b"\xb3\x5e", at


def too_many(n):
    # Upstream prints 256 even for a smaller max_symbol.
    return f"There are too many symbols in this distribution: {n}. Max: 256"


def parse(raw, maximum, limit, counts):
    """Recognize prefixes of normalized counts. Keep partial fields on failure."""
    log, probs, at = 0, [], 0
    bits = int.from_bytes(raw, "little")

    def read(n):
        nonlocal at
        left = 8 * len(raw) - at
        if left < n:
            counts["short"] += 1
            raise EOFError(f"NotEnoughRemainingBits {{ requested: {n}, remaining: {left} }}")
        at += n
        return (bits >> (at - n)) % (1 << n)

    try:
        log = 5 + read(4)
        if log > maximum:
            counts["large"] += 1
            return log, probs, 0, f"Found FSE acc_log: {log} bigger than allowed maximum in this case: {maximum}"
        left = 1 << log
        while left:
            n = (left + 1).bit_length()
            code = read(n)
            half = 1 << (n - 1)
            short = 2 * half - 2 - left
            low = code % half
            if low < short:
                counts["rewind"] += 1
                at -= 1
                value = low
            elif code >= half:
                counts["high"] += 1
                value = code - short
            else:
                counts["low"] += 1
                value = code
            p = value - 1
            probs.append(p)
            left -= abs(p)
            if p == 0:
                while True:
                    run = read(2)
                    counts["run" + str(run)] += 1
                    probs.extend([0] * run)
                    if run < 3:
                        break
        if len(probs) > limit + 1:
            counts["excess"] += 1
            return log, probs, 0, too_many(len(probs))
        counts["wire"] += 1
        counts["offset" + str(at % 8)] += 1
        return log, probs, (at + 7) // 8, ""
    except EOFError as error:
        return log, probs, 0, str(error)


def spread(log, probs):
    """Use the standard next-state formula, independently of ruzstd's slice arithmetic."""
    total = 1 << log
    if not 5 <= log <= 9 or any(p < -1 for p in probs) or sum(map(abs, probs)) != total or len(probs) > 256:
        raise ValueError("invalid distribution")
    reserved = [i for i, p in enumerate(probs) if p == -1]
    border = total - len(reserved)
    step = total // 2 + total // 8 + 3
    positions = [(i * step) % total for i in range(total)]
    slots = (i for i in positions if i < border)
    symbols = [0] * border + reserved[::-1]
    for sym, p in enumerate(probs):
        for _ in range(p):
            symbols[next(slots)] = sym
    next_state = list(map(abs, probs))
    for sym in symbols:
        state = next_state[sym]
        next_state[sym] += 1
        width = log + 1 - state.bit_length()
        base = (state << width) - total
        if base < 0 or base + (1 << width) > total:
            raise ValueError("state outside table")
        yield sym, width, base


def entry(e):
    return struct.pack("<BBI", *e)


def table(log, probs, entries):
    return bytes([log]) + number(len(probs)) + signed(probs) + number(len(entries)) + b"".join(map(entry, entries))


def stream(raw, log, entries, steps, counts):
    """Read from the most significant end and continue with zeros after exhaustion."""
    size = len(raw) * 8
    first = entry(entries[0] if entries else (0, 0, 0))
    if log == 0:
        return first + field(b"Tried to use an uninitialized table!") + first + struct.pack("<q", size)
    out = bytearray(first + field(b""))
    bits = int.from_bytes(raw, "little")
    left = size
    width, base = log, 0
    for _ in range(steps + 1):
        left -= width
        v = bits >> left if left >= 0 else bits << -left if left + width > 0 else 0
        index = base + v % (1 << width)
        sym, width, base = entries[index]
        out += bytes([sym]) + entry(entries[index]) + struct.pack("<q", left)
        counts["states"] += 1
        if left < 0:
            counts["padded"] += 1
        if width == 0:
            counts["constant"] += 1
    return out


@dataclass(frozen=True)
class Case:
    wire: bytes
    payload: bytes = b""
    steps: int = 0
    maximum: int = 9
    limit: int = 255
    direct: bool = False
    reuse: bool = False

    def request(self):
        flags = self.direct + 2 * self.reuse
        return struct.pack("<BBBH", flags, self.limit, self.maximum, self.steps) + field(self.wire) + field(self.payload)

    def answer(self, counts):
        log, probs, entries = 0, [], []
        if self.reuse:
            log, probs = 5, [32]
            entries = list(spread(log, probs))
            counts["reuse"] += 1
        if self.direct:
            counts["direct"] += 1
            used, error = 0, ""
            if not self.maximum:
                error = "Acclog must be at least 1"
            else:
                log = self.maximum
                probs = [n for n, in struct.iter_unpack("<i", self.wire)]
                if len(probs) > self.limit + 1:
                    error = too_many(len(probs))
        else:
            log, probs, used, error = parse(self.wire, self.maximum, self.limit, counts)
        if error:
            counts["errors"] += 1
        else:
            counts["tables"] += 1
            entries = list(spread(log, probs))
            counts["entries"] += len(entries)
        snapshot = table(log, probs, entries)
        out = bytearray(number(used) + field(error.encode()) + snapshot)
        if not error:
            out += stream(self.payload, log, entries, self.steps, counts)
        if self.reuse:
            out += snapshot + field(too_many(2).encode()) + table(5, [31, 1], entries)
            out += table(0, [], []) + stream(self.payload, 0, [], self.steps, counts)
        return out


def small():
    header, _ = encode(6, [0, 0, -1, 3, 2, 2, 56])
    yield Case(header, b"\x81\x7b\xa1", 71, reuse=True)
    yield Case(header[:2], reuse=True)
    yield Case(b"\x0f", b"\x18", maximum=8, reuse=True)
    yield Case(b"", reuse=True)
    yield Case(header, limit=1)
    yield Case(signed([32]), b"\x08", 8, 5, direct=True)
    yield Case(signed([32]), maximum=0, direct=True, reuse=True)
    yield Case(signed([31, 1]), maximum=5, limit=0, direct=True)


def data(items):
    counts = Counter()
    wire, expected = bytearray(), bytearray()
    for item in items:
        counts["cases"] += 1
        wire += item.request()
        expected += item.answer(counts)
    return bytes(wire), bytes(expected), dict(counts, response=sha256(expected).hexdigest())


def samples(rng, log):
    total = 1 << log
    yield [-1] * min(255, total - 1) + [total - min(255, total - 1)]
    yield [-1] * total
    yield [0] * 255 + [total]
    yield [0] * 256 + [total]
    yield [1] * total
    yield [total - 1, -1]
    for _ in range(12):
        n = rng.randint(2, min(96, total))
        cuts = [0, *sorted(rng.sample(range(1, total), n - 1)), total]
        probs = []
        for i in range(n):
            count = cuts[i + 1] - cuts[i]
            if rng.random() < .15:
                probs.extend([0] * rng.randint(1, 8))
            probs.append(-1 if count == 1 and rng.randrange(2) else count)
        yield probs


def cases():
    yield from small()
    # The successful 16-bit table needs a seventeenth bit of lookahead.
    raw, _ = encode(5, [1, 30, -1])
    yield Case(raw[:2])
    yield Case(raw[:3], b"\xfe", 31)
    rng = random.Random(0x289db)
    for log in range(5, 10):
        total = 1 << log
        # Every positive frequency and every legal rank for that frequency.
        for first in range(1, total + 1):
            probs = [first] if first == total else [first, total - first]
            raw, _ = encode(log, probs)
            yield Case(raw, rng.randbytes(9), 43, log, 1, reuse=first % 15 == 0)
        for probs in samples(rng, log):
            header, at = encode(log, probs)
            body = rng.randbytes(rng.randrange(67))
            yield Case(header, body, 133, log, reuse=True)
            yield Case(signed(probs), body, 133, log, direct=True)
            yield Case(header, maximum=log - 1)
            if len(probs) > 1 and len(probs) <= 256:
                yield Case(header, maximum=log, limit=len(probs) - 2, reuse=True)
            for cut in range((at + 7) // 8 + 1):
                yield Case(header[:cut], body, 19, log, reuse=cut == 1)
            for i in range(min(8, at)):
                corrupt = bytearray(header)
                bit = rng.randrange(at)
                corrupt[bit // 8] ^= 1 << (bit % 8)
                yield Case(corrupt, body, 19, log)
        # All state numbers reachable from the first reverse read.
        raw, _ = encode(log, [total // 2 - 1, total // 2, -1])
        for i in range(total):
            yield Case(raw, (i << (16 - log)).to_bytes(2, "little"), 5, log)
        for _ in range(128):
            yield Case(rng.randbytes(rng.randrange(65)), rng.randbytes(4), 63, log, rng.randrange(256))
