"""Independent whole-string oracle for optimized reverse Zstd field reads."""
from collections import Counter
from hashlib import sha256
import random
import struct

from ruzstd_inputs import checked


class Window:
    """Use absolute bit offsets, including a notional empty initial window."""
    def __init__(self, source, counts):
        self.bits = "".join(f"{b:08b}" for b in reversed(source))
        self.at = 0
        self.window = -64
        self.counts = counts

    def field(self, width, offset=0):
        start = self.at + offset
        return int(self.bits[start:start + width].ljust(width, "0") or "0", 2)

    def refill(self):
        boundary = len(self.bits) - 64
        if self.at < self.window + 8:
            kind = "keep"
        elif self.at // 8 * 8 <= boundary:
            self.window = self.at // 8 * 8
            kind = "word"
        else:
            if self.window < boundary:
                kind = "last" if boundary >= 0 else "short"
            else:
                kind = "zero" if self.at == self.window + 64 else "padding"
            self.window = self.at
        self.counts["refill"] += 1
        self.counts[kind] += 1

    def advance(self, width):
        if self.at + width > self.window + 64:
            raise ValueError("consumed outside window")
        self.at += width

    def operation(self, op, n=0, m=0, k=0):
        if (op not in range(6) or not 0 <= n <= (64 if op == 4 else 56) or not 0 <= m <= 56
                or not 0 <= k <= 56 or (op not in (2, 5) and (m or k)) or (op == 0 and n)):
            raise ValueError("bad opcode or width")
        fields = (0, 0, 0)
        if op == 0:
            self.refill()
        elif op == 4:
            self.advance(n)
            self.counts["skip"] += 1
        else:
            width = n + m + k
            # Read all returned fields before modeling cache refreshes.
            fields = self.field(n), self.field(m, n), self.field(k, n + m)
            if op == 2 and width <= 56:
                self.counts["packed"] += 1
                self.refill()
                self.advance(width)
            elif op in (1, 2):
                self.counts["split" if op == 2 else "get"] += 1
                for size in (n, m, k):
                    if self.at + size > self.window + 64:
                        self.refill()
                    self.advance(size)
            else:
                if width > 56 or self.at + width > self.window + 64:
                    raise ValueError("peek outside window")
                self.counts["peek3" if op == 5 else "peek"] += 1
        return fields

    def encode(self, fields):
        # The full logical stream is preceded by a zero word and padded
        # indefinitely on the right. The last refill chooses one window.
        end = self.window + 64
        cached = int(self.bits[max(0, self.window):end].ljust(64, "0"), 2)
        index = max(0, (len(self.bits) - end) // 8)
        extra = max(0, end - len(self.bits))
        remaining = len(self.bits) - self.at
        if remaining < 0:
            self.counts["over"] += 1
        return struct.pack("<QQQqQBQQ", *fields, remaining, index, self.at - self.window, extra, cached)


def sample(source, triples, ops=()):
    return source, bytes(x for row in triples for x in row), [tuple(step) + (0,) * (4 - len(step)) for step in ops]


def small():
    groups = [(0, 0, 0), (1, 0, 0), (0, 0, 55), (31, 9, 16), (31, 10, 16), (56, 56, 56), (0, 56, 1)]
    for size in (0, 1, 7, 8, 9, 16, 33):
        source = bytes(1 + 7 * j for j in range(size))
        ops = [(3, 0), (5, 0, 0, 0), (0,), (0,), (5, 4, 0, 52), (3, 56), (4, 7), (0,), (4, 4),
               (0,), (1, 53), (2, 30, 15, 12), (0,), (2, 0, 16, 3), (0,), (1, 54), (1, 56), (1, 32)]
        yield sample(source, groups, ops)


def cases():
    yield sample(b"", [])
    yield from small()
    rng = random.Random(0x8F63)
    for size in range(66):
        # Every possible window alignment, including zero and full skips.
        source = rng.randbytes(size)
        for used in range(65):
            width = min(64 - used, 56)
            ops = [(0,), (4, used), (3, width), (5, width // 2, 0, width - width // 2), (0,),
                   (1, width), (2, 56, 0, 0), (2, 1, 0, 56), (1, 56)]
            yield sample(source, [], ops)
    # Every partition of each packed total plus the first split. Independent
    # one-bit overreads, empty fields, and maximum-width triples are included.
    for total in range(58):
        triples = [(a, b, total - a - b) for a in range(min(total, 56) + 1)
                   for b in range(min(total - a, 56) + 1) if total - a - b <= 56]
        yield sample(rng.randbytes(total * len(triples) // 8), triples, ((2, *row) for row in triples))
    for size in (1, 17, 512, 1023, 1024, 4097):
        for n in range(57):
            ops = [(1, n)] * ((size * 8 // max(n, 7)) + 4)
            yield sample(rng.randbytes(size), [(n, n, n)] * 4, ops)
    for path in sorted((checked() / "decodecorpus_files").glob("*.zst")):
        # Entropy-rich byte inputs. The full frame experiment separately
        # observes the actual decoder's field choices under GDB.
        source = path.read_bytes()[-4096:]
        triples = [(rng.randrange(32), rng.randrange(17), rng.randrange(17)) for _ in range(len(source) // 4 + 7)]
        yield sample(source, triples, ((2, *row) for row in triples))


def data(entries):
    counts = Counter()
    requests = bytearray()
    response = bytearray()
    for source, widths, operations in entries:
        if len(widths) % 3 or any(w > 56 for w in widths):
            raise ValueError("bad sweep widths")
        counts["cases"] += 1
        counts["steps"] += len(operations)
        counts["triples"] += len(widths) // 3
        requests += struct.pack("<III", len(source), len(widths), len(operations)) + source + widths
        state = Window(source, counts)
        for step in operations:
            requests += bytes(step)
            fields = state.operation(*step)
            response += state.encode(fields)
        response += struct.pack("<q", 8 * len(source) - sum(widths))
        # Flat bit cursor. There are no refill or grouping rules here.
        at = 0
        for n in widths:
            bits = state.bits[at:at + n].ljust(n, "0")
            response += struct.pack("<Q", int(bits or "0", 2))
            at += n
    return bytes(requests), bytes(response), dict(counts, response=sha256(response).hexdigest())
