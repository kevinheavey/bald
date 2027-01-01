"""Wire and state oracles for short, incorrect and adjacent zlib and gzip trailers."""
from collections import Counter
from dataclasses import dataclass
from random import Random
from struct import Struct, pack
import zlib

from deflate_cases import exact
from deflate_wire import walk
from inflate_match_cases import stored

BAD_SUM = b"incorrect data check"
BAD_SIZE = b"incorrect length check"
GUARD = b"\xe2"
CHECK, DONE, BAD, LENGTH, TYPE_DO = 0, 1, 2, 3, 5
RESULT = Struct("<bQQB")
STATE = Struct("<5B4Q10I")
PLAIN = [0, 1, 2, 3, 16, 31, 32, 33, 257, 258, 259, 260, 261, 512, 5551, 5552, 5553, 32767, 32768, 32769,
         65535, 65536, 262144]
DEFAULT = (0, 2, 4)
FLUSHES = (*DEFAULT, 5, 6)


@dataclass(frozen=True)
class Session:
    bits: int
    data: bytes
    wire: bytes
    start: int
    schedule: tuple
    history: tuple = ()

    def before(self):
        end = 2
        for chunk in self.history:
            end += len(chunk) + 5
            yield 0, end, len(chunk)

    def request(self):
        steps = (*self.before(), *self.schedule)
        base = pack("<3I", self.bits, len(steps), len(self.wire)) + self.wire
        return base + b"".join(pack("<III", *step) for step in steps)


def member(data, bits, level):
    obj = zlib.compressobj(level, zlib.DEFLATED, bits)
    wire = obj.compress(data) + obj.flush()
    if exact(wire, bits) != data:
        raise ValueError("invalid fixture")
    size = 8 if bits > 15 else 4
    trailer = pack("<II", zlib.crc32(data), len(data)) if bits > 15 else pack(">I", zlib.adler32(data))
    if not wire.endswith(trailer):
        raise ValueError("wrong independent trailer")
    return wire, size


def session(data, bits, level, first, flush, bit=None, *, trailing=b"", spare=3, final=None, retry=0, repeat=True):
    wire, size = member(data, bits, level)
    pos = len(wire) - size
    if bit is not None:
        byte = pos + bit // 8
        wire = wire[:byte] + bytes([wire[byte] ^ (1 << (bit % 8))]) + wire[byte + 1:]
    wire += trailing
    last = len(wire) if final is None else pos + final
    if not 0 <= first <= size or not pos + first <= last <= len(wire):
        raise ValueError("bad end point")
    plan = [(flush, pos + first, len(data) + spare), (retry, last, 0)]
    if repeat:
        plan += [(4, last, 17)]
    return Session(bits, data, wire, pos, tuple(plan))


def layout():
    # Each short cut, later short cut or exact read, and all flushes
    # after entering Check. Include two different trailing members.
    for i, n in enumerate((0, 1, 258, 260, 537, 4095)):
        data = Random(100 + n).randbytes(n)
        suffix = (b"extra!", zlib.compress(b"next member"))[i % 2]
        for cut in range(4):
            for stop in (*range(cut, 5), 4 + len(suffix)):
                for flush in DEFAULT:
                    for retry in FLUSHES:
                        yield session(data, 15, i % 2, cut, flush, trailing=suffix, spare=0, final=stop, retry=retry)


def sizes(gzip=False):
    for i, n in enumerate(PLAIN):
        seed = b"file.cc\0section_03" if i % 2 else bytes(range(251))
        data = (seed * ((n + len(seed) - 1) // len(seed)))[:n]
        bits = 15 + 16 * gzip
        size = 8 if gzip else 4
        for j, first in enumerate((0, 1, size - 1, size)):
            yield session(data, bits, (0, 1, 6, 9)[j], first, DEFAULT[i % 3], (8 * size - 1) if j % 2 else None,
                          trailing=b"xxxx" * 9, spare=(0, 1, 259, 260)[j], retry=FLUSHES[i % 5])


def damaged(gzip=False):
    # Exhaust every single-bit error, including gzip's length field.
    bits = 15 + 16 * gzip
    size = 8 if gzip else 4
    for b in range(size * 8):
        data = Random(113 + b).randbytes(251 + b)
        for cut in range(size + 1):
            yield session(data, bits, b % 2, cut, DEFAULT[(b + cut) % 3], b,
                          trailing=b"\0" * 12, retry=FLUSHES[(b + cut) % 5])


def drains(gzip=False):
    # A byte per step, with intervening empty reads. The small windows
    # force history replacement on the call that first enters Check.
    for i, bits in enumerate(range(9, 16)):
        n = (1 << bits) + i - 3
        data = (bytes(range(256)) * (n // 256 + 1))[:n]
        bits += 16 * gzip
        for level in (0, 6):
            wire, size = member(data, bits, level)
            pos = len(wire) - size
            plan = [(DEFAULT[i % 3], pos, n + 7)]
            for k in range(size + 1):
                plan += [(0, pos + k, 0), (FLUSHES[k % 5], pos + k, k)]
            yield Session(bits, data, wire, pos, tuple(plan))


def resumed():
    # Inflate a series of independent non-final stored blocks first.
    # Cover a partially full window, a split write across its end and a
    # complete replacement. The final block has its own history-free codes.
    rng = Random(312)
    for bits in (9, 12, 15):
        size = 1 << bits
        for i, chunks in enumerate(((19,), (size - 9,), (size - 9, 12), (size + 5, 17, 29))):
            history = tuple(rng.randbytes(n) for n in chunks)
            prefix = b"".join(stored(piece) for piece in history)
            data = (b"aligned." * (size // 4 + 1))[:(0, 13, size - 1, size + 1)[i]]
            tail, _ = member(data, bits, 6)
            body = tail[:2] + prefix + tail[2:-4]
            checksum = zlib.adler32(b"".join(history) + data)
            good = body + pack(">I", checksum)
            if exact(good, bits) != b"".join(history) + data:
                raise ValueError("invalid resume")
            for cut in range(5):
                for bad in (False, True):
                    pos = len(body)
                    wire = body + pack(">I", checksum ^ int(bad)) + zlib.compress(b"other")
                    plan = ((DEFAULT[(cut + bad) % 3], pos + cut, len(data) + 37),
                            (FLUSHES[cut], len(wire), 0), (4, len(wire), 7))
                    yield Session(bits, data, wire, pos, plan, history)


def image(item, stats, offset=0):
    room = item.schedule[0][2]
    start = offset or (10 if item.bits > 15 else 2)
    raw = item.wire[start:item.start]
    buf = bytearray(GUARD * room)
    last = walk(raw, buf, stats)[-1]
    if last.produced != len(item.data) or buf[:last.produced] != item.data or (last.end + 7) // 8 != len(raw):
        raise ValueError("incorrect member boundary or decoded bytes")
    spare = buf[last.produced:]
    stats["changed_spare"] += int(spare != GUARD * len(spare))
    return buf


@dataclass
class Prefix:
    size: int
    used: int = 0
    total: int = 0
    digest: int = 1
    recent: bytes = b""
    head: int = 0

    def add(self, chunk):
        self.recent = (self.recent + chunk)[-self.size:]
        self.head = 0 if len(chunk) >= self.size else (self.head + len(chunk)) % self.size

    def physical(self):
        # Rotate chronological data to the physical write head.
        return self.recent[-self.head:] + self.recent[:-self.head]


def preamble(item, stats):
    state = Prefix(1 << (item.bits & 15), digest=0 if item.bits > 15 else 1)
    log = bytearray()
    for chunk, (_, end, room) in zip(item.history, item.before(), strict=True):
        state.add(chunk)
        shown = state.digest
        state.digest = zlib.adler32(chunk, shown)
        state.total += len(chunk)
        log += RESULT.pack(0, end, state.total, 0)
        log += STATE.pack(TYPE_DO, 0, 5, 0, 0, 0, end, state.total, state.total, 0, 0, end - state.used, room,
                          shown, state.digest, 0, state.size, len(state.recent), state.head)
        log += state.physical() + GUARD + chunk + GUARD
        stats["calls"] += 1
        stats["status.0"] += 1
        stats["bits.0"] += 1
        stats["lag"] += int(shown != state.digest)
        stats["prior"] += 1
        state.used = end
    return log, state


def expected(item, stats):
    wire, data = item.wire, item.data
    start = item.start
    gzip = item.bits > 15
    log, history = preamble(item, stats)
    size = history.size
    total = history.total + len(data)
    digest = zlib.crc32(data) if gzip else zlib.adler32(data, history.digest)
    given = int.from_bytes(wire[start:start + 4], "little" if gzip else "big")
    length = int.from_bytes(wire[start + 4:start + 8], "little")
    crc_bad = digest != given
    stop = start + (8 if gzip and not crc_bad else 4)
    old = history.used
    internal = history.digest
    prior = CHECK
    for i, (flush, end, room) in enumerate(item.schedule):
        used = min(end, stop)
        if not old <= used <= end <= len(wire) or end < start:
            raise ValueError("unexpected decoder boundary")
        chunk = b"" if i else data
        taken = used - old
        shown = internal
        message = b""
        if used < start + 4:
            mode = CHECK
            saved = wire[start:used]
            if not gzip:
                internal = digest
        else:
            shown = internal = digest
            if crc_bad:
                message = BAD_SUM
                mode = BAD
                saved = wire[start:start + 4]
            elif gzip and used < stop:
                mode = LENGTH
                saved = wire[start + 4:used]
            elif gzip and length != len(data):
                message = BAD_SIZE
                mode = BAD
                saved = wire[start + 4:used]
            else:
                mode = DONE
                saved = b""
        rc = -3 if mode == BAD else 1 if mode == DONE else -5 if flush == 4 or (not chunk and not taken) else 0
        if i == 0 and mode == CHECK:
            history.add(data)
        spare = room - len(chunk)
        # Once Check has the entire checksum it accounts for the payload
        # itself, so the epilogue must see zero outstanding output bytes.
        available = room if mode == CHECK else spare
        count = len(saved) * 8
        log += RESULT.pack(rc, used, total, len(message)) + message
        log += STATE.pack(mode, count, 6 if gzip else 5, gzip, bool(message), int.from_bytes(saved, "little"),
                    used, total, total, end - used, spare, end - old, available, shown, internal,
                    64 | count, size, len(history.recent), history.head)
        log += history.physical() + GUARD + (image(item, stats, history.used) if not i else GUARD * room) + GUARD
        stats["calls"] += 1
        stats[f"status.{rc}"] += 1
        stats[f"bits.{count}"] += 1
        stats["lag"] += int(shown != internal)
        stats["extra"] += int(end > used)
        stats["length"] += int(mode == LENGTH)
        stats["repeat"] += int(i and prior in (DONE, BAD))
        stats["no_progress"] += int(taken == 0 and not chunk)
        stats["bad_sum"] += int(message == BAD_SUM)
        stats["bad_length"] += int(message == BAD_SIZE)
        stats["window_replaced"] += int(i == 0 and mode == CHECK and len(data) >= size)
        stats["truncated"] += int(i + 1 == len(item.schedule) and mode in (CHECK, LENGTH))
        old = used
        prior = mode
    stats["sessions"] += 1
    return log


def divided(item, trace, stats):
    """Project the two Check calls from the full wire client and its byte-exact trace."""
    (flush, middle, room), (retry, end, last_room) = item.schedule[:2]
    cut = middle - item.start
    if item.bits > 15 or cut >= 4 or last_room != 0:
        raise ValueError("requires split zlib check with empty retry output")
    n = len(item.data)
    prefix, prev = preamble(item, Counter())
    if not trace.startswith(prefix):
        raise ValueError("wrong prior state")
    trace = trace[len(prefix):]
    request = (pack("<6I", prev.size, len(prev.recent), prev.head, prev.used, prev.total, prev.digest)
               + prev.physical() + pack("<I", end - prev.used) + item.wire[prev.used:end]
               + pack("<4I", item.start - prev.used, cut, n, room)
               + image(item, Counter(), prev.used) + pack("<2I", flush, retry))
    first, consumed, produced, msg = RESULT.unpack_from(trace)
    before = STATE.unpack_from(trace, RESULT.size)
    if before[0] != CHECK or msg or consumed != middle or produced != n + prev.total:
        raise ValueError("unexpected first state")
    pos = RESULT.size + STATE.size + before[17] + room + 2
    status, total, total_out, msg = RESULT.unpack_from(trace, pos)
    pos += RESULT.size
    message = trace[pos:pos + msg] + (b"\0" if msg else b"")
    pos += msg
    after = STATE.unpack_from(trace, pos)
    pos += STATE.size
    window = trace[pos:pos + after[17]]
    if before[14] != after[13] or after[6:9] != (total, total_out, total_out):
        raise ValueError("unexpected retry state")
    stats["divided"] += 1
    stats[f"divided.{status}"] += 1
    expected = (pack("<bIIbBBQI", first, before[13], before[14], status, *after[:2], after[5], after[14])
                + pack("<4Q7IB", total, total_out, total - middle, 0, after[13], after[9], after[10],
                       *after[15:], len(message)) + message + window)
    return request, expected


def matrix(items):
    request = bytearray()
    answer = bytearray()
    checked = bytearray()
    verdict = bytearray()
    stats = Counter()
    for item in items:
        request += item.request()
        trace = expected(item, stats)
        answer += trace
        if item.bits <= 15 and item.schedule[0][1] < item.start + 4:
            query, result = divided(item, trace, stats)
            checked += query
            verdict += result
    return request, answer, checked, verdict, stats
