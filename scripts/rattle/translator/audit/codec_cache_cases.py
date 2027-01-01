"""Input references in cached Bald debug compression pieces."""
from dataclasses import dataclass
from random import Random
from struct import pack

MAX = (1 << 64) - 1
WORD = (1 << 32) - 1
OK, SHORT, BAD, HEADER = range(4)


def word(n):
    return pack("<I", n)


def literal(data):
    return b"\0" + word(len(data)) + data


def ref(pos, n):
    return b"\1" + word(pos) + word(n)


def record(n, fields):
    return b"\1" + word(n) + fields


def blob(data):
    return pack("<Q", len(data)) + data


def announced(n, data, minimum):
    size = int.from_bytes(data[1:5], "little")
    if data[:1] == b"\1" and 5 <= len(data) <= 2*n + 4097 and minimum <= size <= 2*n + 4096 <= MAX:
        return size
    return MAX


def part(n, data, pos, room):
    view = data[pos:pos + 9]
    if len(view) >= 5 and view[0] == 0:
        size = int.from_bytes(view[1:5], "little")
        end = pos + 5 + size
        if end <= len(data) and size <= room:
            return 0, end, pos + 5, size
    if len(view) == 9 and view[0] == 1:
        start = int.from_bytes(view[1:5], "little")
        size = int.from_bytes(view[5:], "little")
        if start + size <= n and size <= room:
            return 1, pos + 9, start, size
    return 2, pos, 0, 0


@dataclass(frozen=True)
class Receipt:
    code: int
    pos: int = 0
    made: bytes = b""
    tags: bytes = b""

    def response(self, details):
        answer = b"\1" + blob(self.made) if self.code == OK else b"\0"
        if details:
            answer += bytes([self.code])
            if self.code != HEADER:
                answer += pack("<QQQ", self.pos, len(self.made), len(self.tags)) + self.made
        return answer


def decode(source, data, minimum):
    size = announced(len(source), data, minimum)
    if size == MAX:
        return Receipt(HEADER)
    out = bytearray()
    tags = bytearray()
    pos = 5
    while pos < len(data):
        kind, end, start, count = part(len(source), data, pos, size - len(out))
        if kind == 2:
            return Receipt(BAD, pos, bytes(out), bytes(tags))
        out.extend((source if kind else data)[start:start + count])
        tags.append(kind)
        pos = end
    return Receipt(OK if len(out) == size else SHORT, pos, bytes(out), bytes(tags))


def sample(source, data, minimum, *, details):
    query = pack("<BQ", int(details), minimum) + blob(data) + blob(source)
    return query, decode(source, data, minimum)


def probes():
    # Exercise arithmetic at word and usize limits without large allocations.
    last = (MAX - 4096) // 2
    for n in (0, 1, 10, WORD - 1, WORD, WORD + 1, 2*WORD, last, last + 1, MAX):
        for size in (0, 1, 4, 5, 4096, WORD):
            for minimum in (0, 1, 5, size + 1, MAX):
                header = record(size, b"")
                for field in (ref(0, size), ref(WORD, size), ref(size, WORD), literal(b"12345"),
                              b"\0" + word(size) + b"1234", b"\xff" + word(0)):
                    data = header + field
                    head = pack("<BQ", 2, minimum) + blob(data)
                    for pos, room in ((0, n), (5, 0), (5, size), (5, MAX), (6, 5), (len(data), 0), (MAX, WORD)):
                        yield (head + pack("<QQQ", n, pos, room),
                               pack("<QBQQQ", announced(n, data, minimum), *part(n, data, pos, room)))


def samples():
    source = b"original\0source"
    n = len(source)
    fields = literal(b"prefix") + ref(0, n) + literal(b"") + ref(n, 0) + ref(3, 4) + literal(b"!")
    valid = record(11+n, fields)
    for minimum in (0, 1, 5, n+11, n+12):
        for i in range(len(valid) + 1):
            yield source, valid[:i], minimum
    for i, value in enumerate(valid):
        for other in sorted({0, 1, 2, 127, 128, 255, value ^ 1} - {value}):
            yield source, valid[:i] + bytes([other]) + valid[i+1:], 1
    yield source[::-1], valid, 5
    for i in (0, 1, 5, n):
        base = literal(source[:i])
        for pos in (0, 1, n-1, n, n+1, WORD):
            for count in (0, 1, 5, n-1, n, n+1, WORD):
                for size in (i, i + min(count, WORD-i), i + n, 4096+2*n, 4097+2*n):
                    yield source, record(size, base + ref(pos, count)), 0
    for length in (0, 1, 5, 1024, 4096, 4097):
        yield b"", record(length, b""), 0
        yield b"", record(length, literal(b"x"*length)), 0
    # 4 + 5*813 + 9*3 = 4096 exactly, with 816 zero-byte steps.
    full = literal(b"")*813 + ref(0, 0)*3
    for tail in (b"", b"\0", ref(0, 1)):
        yield b"", record(0, full + tail), 0
    rng = Random(307)
    for size in (1, 16, 1023, 1024, 1025, 4095, 4096, 4097, 31744, 65535, 131072, 262144):
        data = rng.randbytes(size)
        for count in (size//2, size, size + 1):
            seq = ref(0, count) + literal(b"\0\xff") + ref(0, size)
            yield data, record(count + 2 + size, seq), 1
        for extra in (4095, 4096, 4097):
            yield data, record(2*size+extra, ref(0, size)*2 + literal(b"\xa5"*extra)), 5
    for _ in range(512):
        size = rng.randrange(1, 384)
        data = rng.randbytes(size)
        output = 0
        seq = b""
        for _ in range(rng.randrange(1, 18)):
            pos = rng.randrange(size + 1)
            count = rng.randrange(size - pos + 1)
            seq += ref(pos, count) if rng.randrange(2) else literal(rng.randbytes(count))
            output += count
        raw = record(output, seq)
        yield data, raw, rng.choice((0, 1, 5))
        i = rng.randrange(len(raw))
        yield data, raw[:i] + bytes([raw[i] ^ (1 << rng.randrange(8))]) + raw[i+1:], 1


def traced():
    for n in (0, 1, 4, 5, 4096, 131072, 262144):
        src = Random(n).randbytes(n)
        head = literal(b"prefix\0") + ref(0, n)
        for i in (-1, 0, 1):
            yield src, record(7 + n + i, head), 5
        yield src, record(7+n, head + ref(n, 0)), 1
        yield src, record(7+n, head + ref(n+1, 0)), 1
        yield src, record(7+n, head)[:-3], 1
        yield src, record(7+n, head), 8+n
