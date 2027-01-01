"""Canonical, bit-at-a-time oracle for the optimized and resumable payload paths."""
from collections import Counter
from dataclasses import dataclass
from functools import lru_cache
from random import Random
from struct import pack

from deflate_wire import Alphabet, FIXED, DIST
from inflate_match_cases import DISTANCES, LENGTHS
import inflate_writer_cases as writer

LEN, TYPE, BAD, LIT, LEN_EXT, DISTANCE, DIST_EXT, MATCH = range(8)
CONTINUE, PAUSE, ERROR = range(3)
LITERAL_CODE, DISTANCE_CODE, TOO_FAR = range(1, 4)
MODES = ("len", "end", "bad", "lit", "len_ext", "dist", "dist_ext", "match")
HISTORY = Random(918).randbytes(32768)


def blob(data):
    return pack("<I", len(data)) + data


@dataclass(frozen=True)
class Case:
    initial: int
    hold: int
    data: bytes
    room: int
    prefix: bytes = b""
    history: bytes = b""
    size: int = 0

    def window(self):
        size = self.size
        if size == 0 and not self.history:
            return 0, 0, bytes(64)
        if size not in (256, 512, 1024, 2048, 4096, 8192, 16384, 32768):
            raise ValueError("invalid window")
        head = len(self.history) % size
        tail = self.history[-size:]
        split = len(tail) - head
        return head, len(tail), tail[split:] + tail[:split] + bytes([0x73]) * (size + 64 - len(tail))

    def request(self):
        if self.initial not in range(8) or (self.room != 0 and (self.room < 260 or len(self.data) < 15)):
            raise ValueError("unsafe payload probe")
        return self.for_dispatch()

    def for_dispatch(self, *, resumed=False):
        if self.initial not in range(15 if resumed else 8):
            raise ValueError("invalid prime")
        head, have, area = self.window()
        fields = pack("<8I", self.room, self.initial, self.hold, len(self.prefix), len(self.data), self.size, head, have)
        return fields + area + self.prefix + self.data


@lru_cache(maxsize=32)
def alphabet(seq):
    return Alphabet(seq).words


class Cursor:
    def __init__(self, case):
        self.b = case.initial
        self.value = case.hold % (1 << self.b) | (int.from_bytes(case.data, "little") << self.b)
        self.available = self.b + 8 * len(case.data)
        self.used = 0

    def read(self, n):
        if self.used + n > self.available:
            return None
        val = (self.value >> self.used) % (1 << n)
        self.used += n
        return val

    def symbol(self, seq, stats, key, root):
        # Deliberately avoid both the production tables and the indexing
        # algorithms. Consume a prefix only once it identifies a leaf.
        code = 0
        for n, codes in enumerate(alphabet(seq) or ({},), 1):
            if self.used + n > self.available:
                if n > root:
                    stats["short_" + key + "_subtable"] += 1
                return None
            code = 2 * code + ((self.value >> (self.used + n - 1)) & 1)
            if code in codes:
                self.used += n
                if n > root:
                    stats["long_" + key] += 1
                return codes[code]
        if max(seq) > 1:
            raise ValueError("unassigned code")
        self.used += 1
        return -1

    def state(self, short):
        n = (self.available - self.b) // 8 if short else max(0, (self.used - self.b + 7) // 8)
        count = self.b + n * 8 - self.used
        if count not in range(23):
            raise ValueError("impossible residue")
        return pack("<IBQ", n, count, (self.value >> self.used) % (1 << count))


def length_extra(code):
    return 0 if code == 285 else max(0, (code - 257) // 4 - 1)


def distance_extra(code):
    return max(0, code // 2 - 1)


def decision(r, l, d, lw, dw, stats, length=0, offset=0, was=0, extra=0):
    """Read one literal, end marker or match. Preserve unused fields."""
    start = r.used
    back = 0

    def finish(mode, error=0):
        stats["slow_" + MODES[mode]] += 1
        if error:
            stats[f"slow_error_{error}"] += 1
        rc = ERROR if error else CONTINUE if mode == TYPE else PAUSE
        return mode, rc, error, length, offset, was, extra, back

    code = r.symbol(l, stats, "length", lw)
    if code is None:
        return finish(LEN)
    back = r.used - start
    length = 0
    if code == 256:
        back = 0xffffffff
        return finish(TYPE)
    if code < 0 or code > 285:
        return finish(BAD, LITERAL_CODE)
    if code < 256:
        length = code
        return finish(LIT)
    extra = length_extra(code)
    length = LENGTHS[code - 257]
    k = r.read(extra)
    if k is None:
        return finish(LEN_EXT)
    back = r.used - start
    length += k
    was = length
    code = r.symbol(d, stats, "distance", dw)
    if code is None:
        return finish(DISTANCE)
    back = r.used - start
    if code < 0 or code > 29:
        return finish(BAD, DISTANCE_CODE)
    extra = distance_extra(code)
    offset = DISTANCES[code]
    k = r.read(extra)
    if k is None:
        return finish(DIST_EXT)
    offset += k
    back = r.used - start
    return finish(MATCH)


def stalled(r, l, d, lw, dw, stats):
    fields = decision(r, l, d, lw, dw, stats)
    short = fields[0] in (LEN, LEN_EXT, DISTANCE, DIST_EXT)
    return pack("<BBB5I", *fields) + r.state(short) + bytes(4)


def expand(job, output, p, distance, size, stats):
    # A logical periodic match never reads padding. The chunk operations
    # can read and write up to 31 spare bytes. Check both views.
    start = p
    head, have, area = job.window()
    linear = job.history[-have:] + output[:p]
    period = linear[-distance:]
    logical = (period * (size // distance + 1))[:size]
    if distance > p:
        past = min(distance - p, size)
        begin = (head - (distance - p)) % job.size
        first = min(past, job.size - begin)
        p = writer.apply(output, p, area, writer.WINDOW, writer.AVX2, begin, first, stats)
        stats["window"] += 1
        if past > first:
            p = writer.apply(output, p, area, writer.WINDOW, writer.AVX2, 0, past - first, stats)
            stats["wrapped"] += 1
        if past < size:
            stats["continued"] += 1
    left = size - (p - start)
    if left:
        p = writer.apply(output, p, b"", writer.MATCH, writer.AVX2, distance, left, stats)
    if p != start + size or output[start:p] != logical:
        raise ValueError("window copy differs from logical history")
    return p


def turn(job, r, l, d, lw, dw, output, p, have, stats):
    start = p
    start_bits = r.used
    after = None
    leads = 0
    mode = LEN
    error = 0
    while True:
        before = r.used
        code = r.symbol(l, stats, "length", lw)
        if code < 0 or code > 285:
            error = LITERAL_CODE
        elif code == 256:
            mode = TYPE
        elif code < 256:
            output[p] = code
            p += 1
            if leads < 2 and r.used - before <= lw:
                leads += 1
                continue
            stats["literal"] += 1
        else:
            size = LENGTHS[code - 257] + r.read(length_extra(code))
            bits = 56 + (job.initial - start_bits) % 8 - (r.used - start_bits)
            stats["refill" if bits < 28 else "prefetched"] += 1
            if bits in (16, 27, 28):
                stats[f"remaining_{bits}"] += 1
            after = r.used
            code = r.symbol(d, stats, "distance", dw)
            if code < 0 or code > 29:
                error = DISTANCE_CODE
            else:
                distance = DISTANCES[code] + r.read(distance_extra(code))
                if distance > p + have:
                    error = TOO_FAR
                else:
                    p = expand(job, output, p, distance, size, stats)
                    stats["match"] += 1
                    if distance == 32768:
                        stats["max_distance"] += 1
        break
    n = r.used - start_bits
    # This tracks the original fast implementation's speculative window
    # only to classify coverage. Reads use the independent canonical tree.
    cached = 56 + (job.initial - start_bits) % 8 - n
    if after is not None and bits < 28:
        cached = 56 + (job.initial - after) % 8 - (r.used - after)
    if error:
        mode = BAD
        stats[f"fast_error_{error}"] += 1
    if n > 68 or p > len(output) or (mode == LEN and p <= start):
        raise ValueError("payload bounds")
    stats[f"fast_{MODES[mode]}"] += 1
    stats[f"prefix_{leads}"] += 1
    stats["max_bits"] += n == 68
    stats["full"] += p - start == 260
    return p, mode, error, cached


def sweep(job, r, l, d, lw, dw, output, stats):
    p = len(job.prefix)
    have = min(job.size, len(job.history))
    rounds = 0
    while True:
        p, mode, error, cached = turn(job, r, l, d, lw, dw, output, p, have, stats)
        rounds += 1
        if mode != LEN:
            break
        remaining = (r.available - r.used) // 8
        room = len(output) - p
        if remaining < 15 or room < 260:
            if rounds > 1:
                stats["stop_input"] += remaining < 15
                stats["stop_output"] += room < 260
            break
        stats["again"] += 1
        stats["input_15"] += remaining == 15
        stats["output_260"] += room == 260
        stats["uncached_root"] += cached < lw
        stats["exhausted"] += cached == 0
    stats["rounds"] += rounds
    if rounds > 1:
        stats["multi_" + MODES[mode]] += 1
    return p, mode, error


def quick(job, r, l, d, lw, dw, stats):
    start = len(job.prefix)
    output = bytearray(job.prefix + bytes([0x9d]) * job.room)
    p, mode, error = sweep(job, r, l, d, lw, dw, output, stats)
    return (pack("<BBB", mode, CONTINUE, error) + bytes(20)
            + r.state(False) + pack("<I", p - start) + output[start:])


def group(l, d, jobs):
    stats = Counter()
    requests, answers = bytearray(), bytearray()
    if bool(l) != bool(d):
        raise ValueError("a pair of tables is required")
    a, b = (l, d) if l else (FIXED, DIST)
    lw, dw = (min(max(a) or 1, 10), min(max(b) or 1, 9)) if l else (9, 5)
    for case in jobs:
        requests.extend(case.request())
        stats["fast" if case.room else "slow"] += 1
        args = (Cursor(case), a, b, lw, dw, stats)
        answers.extend(quick(case, *args) if case.room else stalled(*args))
    return blob(bytes(l)) + blob(bytes(d)) + blob(requests), bytes(answers), stats
