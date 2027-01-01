"""Sequence execution and physical histories, independent of the bit decoder."""
from collections import Counter
from dataclasses import dataclass
from itertools import product
from random import Random
from struct import pack

import ruzstd_history_cases as ring

OFFSETS = (1, 4, 8)
# Only draining advances this hash. Sequence execution alone must
# preserve the XXH64 value of an empty input with a zero seed.
EMPTY_HASH = 0xef46db3751d8e999


@dataclass(frozen=True)
class Session:
    name: str
    data: bytes
    head: int
    used: int
    steps: tuple
    dictionary: bytes = b""
    count: int = 0
    window: int = 0
    offsets: tuple = OFFSETS


def change(offsets, ll, code):
    if not 1 <= code <= 0xffffffff or not offsets[0]:
        raise ValueError("illegal starting offset")
    if code > 3:
        return (code - 3, *offsets[:2])
    rank = code - int(ll != 0)
    if rank == 3:
        return (offsets[0] - 1, *offsets[:2])
    return (offsets[rank], *offsets[:rank], *offsets[rank+1:])


def field(text):
    return pack("<I", len(text)) + text.encode("ascii")


class History(ring.Model):
    def __init__(self, case, stats):
        super().__init__(case, stats)
        self.offsets = case.offsets

    def literals(self, data):
        for value in data:
            self.data[self.tail()] = value
            self.live.append(value)
        self.counter += len(data)

    def block(self, raw, sequences):
        total = len(raw) + sum(m for _, m, _ in sequences)
        if (total >= 1 << 32 or len(self.live) + total >= self.cap or self.counter + total >= 1 << 64
                or not self.offsets[0]):
            raise ValueError("outside preallocated execution contract")
        self.stats["blocks"] += 1
        initial, consumed = len(self.live), 0
        for ll, ml, code in sequences:
            self.stats["sequences"] += 1
            end = consumed + ll
            if end > len(raw):
                self.stats["short_literals"] += 1
                return (f"Sequence wants to copy up to byte {end}. Bytes in literalsbuffer: {len(raw)}",
                        f"NotEnoughBytesForSequence {{ wanted: {end}, have: {len(raw)} }}")
            self.literals(raw[consumed:end])
            consumed = end
            self.stats[f"offset_{int(ll != 0)}_{min(code, 4)}"] += 1
            self.offsets = change(self.offsets, ll, code)
            distance = self.offsets[0]
            if distance == 0:
                self.stats["zero"] += 1
                return "Illegal offset: 0 found", "ZeroOffset"
            if ml:
                result, a, b, _ = self.repeat(distance, ml)
                if result == ring.SHORT:
                    self.stats["short_dict"] += 1
                    note = f"NotEnoughBytesInDictionary {{ got: {a}, need: {b} }}"
                elif result == ring.DISTANT:
                    self.stats["distant"] += 1
                    note = f"OffsetTooBig {{ offset: {a}, buf_len: {b} }}"
                if result != ring.OK:
                    return note, f"DecodebufferError({note})"
        if consumed < len(raw):
            self.stats["tail"] += 1
            self.literals(raw[consumed:])
        if initial + total != len(self.live):
            raise ValueError("incorrect generated length")
        self.stats["success"] += 1
        return "", ""

    def snapshot(self, message, debug):
        return (field(message) + field(debug)
                + pack("<IIIQIIQ", *self.offsets, self.counter, self.tail(), len(self.live), EMPTY_HASH) + self.data)


def data(cases):
    request, answers, stats = bytearray(), bytearray(), Counter()
    for case in cases:
        stats["sessions"] += 1
        h = History(case, stats)
        request += ring.HEADER.pack(h.cap, h.head, h.tail(), len(h.dictionary), h.counter, h.window, len(case.steps))
        request += pack("<III", *case.offsets) + case.data + case.dictionary
        for literals, sequences in case.steps:
            request += pack("<II", len(literals), len(sequences)) + literals
            for seq in sequences:
                request += pack("<III", *seq)
            status = h.block(literals, sequences)
            stats["answer_bytes"] += h.cap
            answers += h.snapshot(*status)
    return bytes(request), bytes(answers), stats


def example(name, steps, *, used=16, head=17, extra=33, offsets=OFFSETS, count=16, window=128, dictionary=b""):
    cap = used + extra + sum(len(raw) + sum(seq[1] for seq in qs) for raw, qs in steps)
    first = head % cap
    raw = (bytes(range(251)) * ((cap + 250) // 251))[:cap]
    return Session(name, raw, first, used, steps, dictionary, count, window, offsets)


def probes():
    yield example("copy", ((b"abc", [(1, 7, 2), (0, 13, 1)]), (b"xyz", [(2, 16, 3)])))
    yield example("underflow", ((b"a", [(1, 3, 4), (1, 3, 5)]),))
    yield example("zero", ((b"", [(0, 4, 3)]),))
    yield example("distant", ((b"def", [(2, 8, 22)]),), window=16)
    for n in (2, 3, 4, 18):
        yield example("dictionary", ((b"", [(0, n, 22)]),), dictionary=b"abcd")
    yield example("short", ((b"", [(0, 7, 22)]),), dictionary=b"ab")
    yield example("trailing", ((b"abcd", []), (b"", [])))


def samples():
    yield from probes()
    # A window can be contiguous or wrapped, and the output can finish
    # immediately before the unused sentinel or leave a wide vector tail.
    for ll, code, history, spare in product((0, 1, 5), (1, 2, 3, 4, 12, 259, 0xffffffff),
                                             ((1, 4, 8), (8, 1, 4), (2, 0, 3)), (1, 17, 49)):
        steps = ((b"hijklmn", [(ll, 19, code)]),)
        for head in (0, 55):
            yield example("permutation", steps, used=32, head=head, extra=spare, offsets=history)
    for count in (15, 16, 17):
        for need in (1, 8, 16, 17):
            for got in (need - 1, need, need + 1):
                for ml in (0, 1, need - 1, need, need + 1, need + 39):
                    yield example("cut", ((b"", [(0, ml, need + 19)]),), count=count, window=16,
                                  dictionary=bytes(range(got)), head=58)
    for ll in (0, 1, 2, 3, 0xffffffff):
        yield example("partial", ((b"abc", [(1, 13, 1), (ll, 33, 2)]), (b"rest", [(1, 19, 1)])))
    for saved in (OFFSETS, (0xffffffff, 1, 2), (2, 1, 0)):
        for ll in (0, 1):
            for code in (1, 2, 3, 4, 0xffffffff):
                yield example("skip", ((b"a", [(ll, 0, code)]),), offsets=saved)
    rng = Random(0xd07c)
    for i in range(960):
        used = rng.randrange(1, 81)
        steps = []
        for _ in range(rng.randint(1, 4)):
            seqs = []
            for _ in range(rng.randint(1, 16)):
                ll = rng.choice((0, 0, 1, 2, 4, 8))
                ml = rng.choice((0, 3, 7, 11, 15, 16, 17, 31, 32, 33, 100))
                # A caller cannot start another block with zero as the last offset.
                # Exercise that failure separately.
                code = rng.choice((1, 2, 3 if ll else 4, 4, 5, 10, 19, 35, rng.randint(4, 96)))
                seqs.append((ll, ml, code))
            n = max(0, sum(q[0] for q in seqs) + rng.randint(-2, 5))
            steps.append((rng.randbytes(n), seqs))
        yield example("multi", tuple(steps), used=used, head=rng.randrange(8192), extra=rng.randint(1, 32),
                      dictionary=rng.randbytes(i % 64), count=used, window=rng.choice((0, used, 128, 32768)))
    yield example("largest", ((rng.randbytes(131071), [(131071, 131074, 1027)]),),
                  used=1024, count=1024, head=140001, extra=1)
    yield example("many", ((b"", [(0, 3, 4)] * 98047),), used=1, count=1, extra=1)
