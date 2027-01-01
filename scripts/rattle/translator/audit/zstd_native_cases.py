"""Bald native Zstd gates, allocation requests, frame completion and cursor movement."""
from dataclasses import dataclass, replace
from random import Random
from struct import Struct, pack

from shard_cases import Case, DECLINED, Frames, HEADER, flip, rle_frame, windows
from zstd_sinks import Independent
import ruzstd_literal_frames
import ruzstd_weights


START = 128 << 10
MAX = (1 << 64) - 1
EVENT = Struct("<BB7Q")
REQUEST = Struct("<4QBQQ")
STEP = Struct("<QQQB")
ANSWER = Struct("<BBBQBQQQB")


def native(length, n):
    return 1 if 4096 <= length <= 8 * n else 2 if length >= START and length > 8 * n else 0


def reserve(length, written, capacity):
    if written == capacity and written < length:
        return min(length, written + max(START, written))
    return capacity


def walk(length, n, rows):
    p = q = cap = 0
    for i, (c, x, y, status) in enumerate(rows, 1):
        goal = reserve(length, q, cap)
        if c < goal or (goal == cap and c != cap):
            return 9, p, q, i
        if c > length:
            return 5, p, q, i
        if not (p <= x <= n and q <= y <= c and status <= 2):
            return 9, p, q, i
        if status == 2:
            return 3, x, y, i
        if not status and x == n:
            return (0 if y == length else 2), x, y, i
        if (p, q) == (x, y):
            return 4, p, q, i
        cap, p, q = c, x, y
    return 9, p, q, len(rows)


def exchange(length, n, bulk, rows, written=0, cap=0):
    route = native(length, n)
    direct = (4 << 20) <= length <= n * 8
    answer = walk(length, n, rows)
    if length > 1 << 32:
        choice = 0
    elif not n:
        choice = 1
    elif (route == 1 and bulk == length) or (route == 2 and answer[0] == 0):
        choice = 2
    else:
        choice = 3 if direct else 4
    key = REQUEST.pack(length, n, written, cap, bulk is not None, bulk or 0, len(rows))
    data = key + b"".join(STEP.pack(*r) for r in rows)
    return data, ANSWER.pack(23, route, direct, reserve(length, written, cap), *answer, choice)


def proposals():
    sizes = (0, 1, 4095, 4096, 4097, START - 1, START, START + 1, 2 * START, 4 << 20, 1 << 32,
             (1 << 32) + 1, MAX - 1, MAX)
    for length in sizes:
        threshold = (length + 7) // 8
        end = min(START, length)
        for n in sorted({0, 1, max(0, threshold - 1), threshold, threshold + 1, MAX // 8, MAX // 8 + 1, MAX}):
            for written in sorted({0, 1, end, max(length - 1, 0), length, MAX // 2, MAX}):
                for cap in sorted({written, 0, MAX}):
                    for bulk in (None, length, max(0, length - 1), min(MAX, length + 1)):
                        yield exchange(length, n, bulk, [], written, cap)
            for c in sorted({0, max(0, end - 1), end, length, min(MAX, length + 1)}):
                for p in sorted({0, n // 2, n, min(n + 1, MAX)}):
                    for q in sorted({0, end, length, min(c + 1, MAX)}):
                        for status in (0, 1, 2, 3):
                            yield exchange(length, n, None, [(c, p, q, status)])
    for length in (0, 1, START, START + 1, 2 * START + 1, 1 << 32, MAX):
        n = 23
        rows = []
        q = cap = 0
        while True:
            c = reserve(length, q, cap)
            for size in sorted({q, max(q - 1, 0), min(c + 1, MAX), c}):
                for p in (0, 1, 2, n):
                    for status in (0, 1, 2):
                        yield exchange(length, n, None, rows + [(c, p, size, status)], q, cap)
            if c == length:
                break
            rows.append((c, 1, c, 1))
            cap = q = c
    # The caller trusts the actual capacity only within the limit.
    for c in (START, START + 1, 2 * START - 1):
        yield exchange(2 * START, 5, None, [(c, 3, START, 0), (c, 4, c, 0), (2 * START, 5, 2 * START, 0)])


@dataclass(frozen=True)
class Event:
    streaming: int
    ok: int
    request: int
    capacity: int
    start: int
    pos: int
    written: int
    made: int
    value: int
    data: bytes

    def row(self):
        return self.capacity, self.pos, self.made, (int(self.value != 0) if self.ok else 2)


def events(log):
    i = 0
    while i < len(log):
        fields = EVENT.unpack_from(log, i)
        i += EVENT.size
        stream, ok, _, cap, start, pos, written, made, value = fields
        if (stream > 1 or ok > 1 or start > pos or not written <= made <= cap or
                made - written > len(log) - i or (not ok and value < MAX - 128)):
            raise ValueError(("invalid Zstd call", fields))
        yield Event(*fields, log[i:i + made - written])
        i += made - written


class Observed(Case):
    def validate(self, header, output):
        super().validate(header, self.plain)
        if bool(output) != (self.op == 35 or bool(native(self.size, len(self.wire)))):
            raise ValueError((self.name, "wrong decoder entry"))


def observation(c):
    if c.op not in (14, 15):
        raise ValueError("expected direct native or streaming query")
    return Observed(**vars(replace(c, op=c.op + 20, name=c.name + "-observed")))


def checked(c, record, header, output):
    log = list(events(record))
    size, n = c.size, len(c.wire)
    bulk, rows, data = None, [], bytearray()
    route = 2 if c.op == 15 else native(size, n)
    if route == 1:
        event, = log
        if ((event.streaming, event.request, event.start, event.pos, event.written) != (0, size, 0, 0, 0)
                or event.capacity != size or event.made != (event.value if event.ok else 0)):
            raise ValueError((c.name, "wrong bulk record"))
        bulk = event.value if event.ok else None
        data.extend(event.data)
        accepted = bulk == size
    elif route == 2:
        p = q = cap = 0
        for event in log:
            need = reserve(size, q, cap)
            if ((event.streaming, event.request, event.start, event.written) != (1, need - cap, p, q)
                    or event.capacity < need or event.capacity > size):
                raise ValueError((c.name, "inconsistent streaming request", p, q, cap))
            p, q, cap = event.pos, event.made, event.capacity
            rows.append(event.row())
            data.extend(event.data)
        code, p, q, end = walk(size, n, rows)
        if code >= 5 or end != len(rows) or q != len(data):
            raise ValueError((c.name, "inconsistent termination", code, end, len(rows)))
        accepted = code == 0
    else:
        if log:
            raise ValueError((c.name, "unexpected native attempt"))
        accepted = False
    if (header != HEADER.pack(0 if accepted else DECLINED, 0, 0)
            or output != (data if accepted else b"") or (accepted and len(output) != size)):
        raise ValueError((c.name, "inconsistent native reply"))
    return exchange(size, n, bulk, rows), log, route


def skip(size, tag=15):
    # Include both forms of magic inside the skipped payload.
    payload = pack("<II", 0xfd2fb528, 0x184d2a50)
    return pack("<II", 0x184d2a50 | tag, size) + (payload * ((size + 7) // 8))[:size]


def samples():
    frames = Frames()
    independent = Independent()
    for c in windows(frames):
        if c.op in (14, 15):
            yield c

    def pair(name, size, wire, plain=None):
        if plain is not None and not frames.matches(wire, plain):
            raise ValueError((name, "independent decoder"))
        if plain is None and size <= 4 << 20:
            result = independent.decode(wire, size)
            if result is not None and len(result) == size:
                raise ValueError((name, "unexpected successful decode"))
        for op in (14, 15):
            ok = plain is not None and (op == 15 or native(size, len(wire)))
            yield Case(f"{name}-{op}", op, 2, size, wire, plain if ok else b"", code=0 if ok else DECLINED)

    # Distinguish rejection by libzstd from the subsequent ruzstd
    # decision. Only the in-range table passes the native calls.
    for table in ruzstd_weights.reader_inputs():
        yield from pair(f"weights-{table.size}-{table.total}", table.size, table.wire,
                        table.plain if table.accepted_native else None)
    for name, size, wire, _ in ruzstd_literal_frames.reader_inputs():
        yield from pair(name, size, wire, None)

    for size in (0, 1, 4095, 4096, START - 1, START, START + 1, START * 2, START * 4 + 1):
        data = b"A" * size
        if size >= 4095:
            for n in range((size + 7) // 8 - 1, (size + 7) // 8 + 2):
                frame = rle_frame(size)
                wire = frame + skip(n - len(frame) - 8)
                yield from pair(f"gate-{size}-{n}", size, wire, data)
        z = independent.frame(data)
        yield from pair(f"checked-{size}", size, z, data)
        for label, wire in (("bad-sum", flip(z)), ("cut", z[:-1]), ("payload", z[:len(z) // 2])):
            yield from pair(f"{label}-{size}", size, wire)
        if size:
            yield from pair(f"under-{size}", size - 1, z)
        yield from pair(f"over-{size}", size + 1, z)
        yield from pair(f"after-{size}", size, z + b"unexpected")

    # Frequent empty frames and skipped bytes force the two kinds of
    # progress apart. Headers after the output fills still matter.
    one = independent.frame(b"x")
    empty = independent.frame(b"")
    body = b"B" * (2 * START + 7)
    member = independent.frame(body)
    yield from pair("many-empty", len(body), empty * 128 + member + empty * 128, body)
    yield from pair("only-empty", 0, empty * 128, b"")
    yield from pair("only-skips", 0, b"".join(skip(i, i) for i in range(16)), b"")
    yield from pair("back-to-back", len(body), member + one)
    for tag in range(16):
        padding = skip(17, tag)
        wire = padding + empty + member + padding
        yield from pair(f"skip-{tag}", len(body), wire, body)
        yield from pair(f"cut-skip-{tag}", len(body), wire[:-tag - 1])
    for i in range(32):
        changed = bytearray(member)
        changed[-4 + i // 8] ^= 1 << (i % 8)
        yield from pair(f"checksum-{i}", len(body), bytes(changed))
    for i in range(len(member)):
        yield from pair(f"prefix-{i}", len(body), member[:i])
    for bound in ((1 << 32) - 1, 1 << 32, (1 << 32) + 1, MAX):
        yield from pair(f"large-{bound}", bound, member)
    for size in (4095, 4096, START, START + 1, (4 << 20) - 1, (4 << 20), (4 << 20) + 1):
        raw = Random(20).randbytes(size)
        wire = independent.frame(raw)
        yield from pair(f"bulk-{size}", size, wire, raw)
        yield from pair(f"bulk-adjacent-{size}", size, wire + skip(9), raw)
        yield from pair(f"bulk-over-{size}", size + 1, wire)
        yield from pair(f"bulk-checksum-{size}", size, flip(wire))
        yield from pair(f"bulk-truncated-{size}", size, wire[:-1])
