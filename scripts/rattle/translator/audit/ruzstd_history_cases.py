"""Preallocated history states and an independent model of every byte, including spare space."""
from collections import Counter
from dataclasses import dataclass
from hashlib import sha256
from random import Random
from struct import Struct

HEADER = Struct("<IIIIQII")
OP = Struct("<BII")
ANSWER = Struct("<BIIQII")
WITHIN, REPEAT = range(2)
OK, SHORT, DISTANT = range(3)


@dataclass(frozen=True)
class Case:
    name: str
    data: bytes
    head: int
    used: int
    steps: tuple
    dictionary: bytes = b""
    count: int = 0
    window: int = 0


class Model:
    def __init__(self, case, stats):
        self.cap = len(case.data)
        if not (case.steps and 0 <= case.head < self.cap and 0 <= case.used < self.cap):
            raise ValueError(("invalid history", case.name))
        self.data = bytearray(case.data)
        self.head = case.head
        self.live = bytearray((case.data[case.head:] + case.data[:case.head])[:case.used])
        self.counter = case.count
        self.window = case.window
        self.dictionary = case.dictionary
        self.stats = stats

    def tail(self):
        return (self.head + len(self.live)) % self.cap

    def copy(self, start, length):
        """Limit each physical transfer by distances to the allocation and logical boundaries."""
        used = len(self.live)
        if start < 0 or start + length > used:
            raise ValueError("source outside history")
        expected = self.live[start:start+length]
        if self.head + start == self.cap:
            # The first pointer is one-past-end. The original '>' test
            # skips the second call when the requested length is zero.
            self.stats["source_at_end"] += 1
            if length == 0:
                return
        pos = 0
        while True:
            src = (self.head + start + pos) % self.cap
            dst = (self.head + used + pos) % self.cap
            available = min(used - start - pos, self.cap - used - pos, self.cap - src, self.cap - dst)
            n = min(available, length - pos)
            rounded = max(16, (n + 15) // 16 * 16)
            width = rounded if rounded <= available else n
            if n == 0 and length != 0 or width and abs(src - dst) < width:
                raise ValueError("invalid physical transfer")
            self.stats["vector" if width == 16 else "vectors" if width == rounded else "exact"] += 1
            self.stats["extra_bytes"] += width - n
            if n == 0 and width:
                self.stats["empty_vector"] += 1
            self.data[dst:dst+width] = self.data[src:src+width]
            pos += n
            if pos == length:
                break
            self.stats["wrap_read" if src + width == self.cap else "wrap_write"] += 1
        self.live.extend(expected)

    def repeat(self, distance, length):
        if distance <= 0:
            raise ValueError("nonpositive distance in overlapping match")
        used = len(self.live)
        origin = used - distance
        if origin < 0:
            if self.counter > self.window:
                message = f"offset: {distance} bigger than buffer: {used}"
                return DISTANT, distance, used, message
            need = -origin
            got = len(self.dictionary)
            if need > got:
                message = f"Need {need} bytes from the dictionary but it is only {got} bytes long"
                return SHORT, got, need, message
            for byte in self.dictionary[got-need:got-need+length]:
                self.data[self.tail()] = byte
                self.live.append(byte)
            if length <= need:
                # The selected Rust version leaves its counter alone here.
                self.stats["dict_only"] += 1
                return OK, 0, 0, ""
            self.stats["dict_prefix"] += 1
            length -= need
            self.counter += need

        # Cross-check the physical copies against a byte-at-a-time LZ
        # recurrence, including overlap within this same match.
        previous = len(self.live)
        period = self.live[-distance:]
        left = length
        while True:
            amount = min(distance, left)
            self.copy(len(self.live) - distance, amount)
            left -= amount
            if left == 0:
                break
            self.stats["overlap"] += 1
        if any(self.live[previous + i] != period[i % distance] for i in range(length)):
            raise ValueError("incorrect match recurrence")
        self.counter += length
        return OK, 0, 0, ""

    def apply(self, op, arg, n):
        if n < 0 or len(self.live) + n >= self.cap:
            raise ValueError("growth out of scope")
        if self.counter + n >= 1 << 64:
            raise ValueError("counter overflow out of scope")
        if op == WITHIN:
            self.copy(arg, n)
            code, a, b, message = OK, 0, 0, ""
        elif op == REPEAT:
            code, a, b, message = self.repeat(arg, n)
        else:
            raise ValueError("unknown history operation")
        self.stats[("ok", "short_dictionary", "offset_too_big")[code]] += 1
        if (len(self.data) != self.cap
                or (self.data[self.head:] + self.data[:self.head])[:len(self.live)] != self.live):
            raise ValueError("incorrect physical output")
        return ANSWER.pack(code, a, b, self.counter, self.tail(), len(message)) + message.encode() + self.data


def data(items):
    request, expected = bytearray(), bytearray()
    stats = Counter()
    for item in items:
        model = Model(item, stats)
        request.extend(HEADER.pack(model.cap, model.head, model.tail(), len(item.dictionary), model.counter,
                                   model.window, len(item.steps)))
        request.extend(item.data)
        request.extend(item.dictionary)
        stats[item.name] += 1
        for step in item.steps:
            request.extend(OP.pack(*step))
            expected.extend(model.apply(*step))
    if not request:
        raise ValueError("empty ring corpus")
    info = dict(counts=stats, bytes=len(request), requests=sha256(request).hexdigest(),
                response_bytes=len(expected), answers=sha256(expected).hexdigest())
    return request, expected, info


def samples():
    rng = Random(8008)
    # Exhaust all non-growing history layouts through one full copy width.
    for cap in range(1, 17):
        raw = rng.randbytes(cap)
        for head in range(cap):
            for used in range(cap):
                for start in range(used + 1):
                    for n in range(min(used - start, cap - used - 1) + 1):
                        yield Case("tiny", raw, head, used, ((WITHIN, start, n),))
    for cap in (31, 32, 33, 48, 49, 63, 64, 65, 127, 128, 129, 257, 1025):
        raw = rng.randbytes(cap)
        for _ in range(1200):
            head, used = rng.randrange(cap), rng.randrange(cap)
            free = cap - used - 1
            start = rng.randrange(used + 1)
            limit = min(used - start, free)
            n = rng.choice([0, limit, min(16, limit), rng.randrange(limit + 1)])
            yield Case("random_copy", raw, head, used, ((WITHIN, start, n),))
            if used:
                offset = rng.randrange(1, used + 1)
                n = rng.choice([0, free, min(offset, free), rng.randrange(free + 1)])
                yield Case("random_match", raw, head, used, ((REPEAT, offset, n),), count=used, window=cap)
    for cap in (65, 129, 513):
        raw = rng.randbytes(cap)
        for i in range(16):
            for n in (0, 1, 2, 15, 16, 17, 31, 32, 33, 47, 48, 49, 63, 64, 65):
                used = cap // 2
                if n > used:
                    continue
                for head in (i, used - i, used + 1 + i, cap - 1 - i):
                    for start in sorted({0, used - n, min(used - n, i)}):
                        yield Case("edge", raw, head, used, ((WITHIN, start, n),))
    # Keep the last usable byte and sentinel distinct. Force high
    # expansion from a one-byte period and cross both ends of the ring.
    for offset in (1, 2, 3, 15, 16, 17, 31, 32, 257, 65536):
        cap = (256 << 10) + offset + 1
        yield Case("long", rng.randbytes(cap), cap - max(offset // 2, 16), offset,
                   ((REPEAT, offset, 256 << 10),), count=offset, window=cap)
    for head in (0, 1, 15, 38, 55, 63, 64):
        for used in (0, 1, 7, 16, 29):
            for count in (used, 32, 33):
                for need in (1, 7, 16, 17, 18, 32):
                    for n in sorted({0, 1, need - 1, need, need + 1, 64 - used}):
                        yield Case("dictionary", rng.randbytes(65), head, used, ((REPEAT, used + need, n),),
                                   rng.randbytes(17), count, 32)
        # A dictionary-only match does not increment the counter. An
        # overlapping match crosses the window, changing the next error.
        yield Case("sequence", rng.randbytes(65), head, 4,
                   ((REPEAT, 11, 2), (REPEAT, 12, 7), (REPEAT, 15, 6),
                    (REPEAT, 13, 23), (WITHIN, 5, 19)), b"dictionary", 32, 32)
