"""Low-bit-first reads, exact rewinds and the forward reader's error priority."""
from collections import Counter
from hashlib import sha256
import random
import struct

MAX = (1 << 64) - 1


def request(source, actions):
    return (struct.pack("<II", len(source), len(actions)) + source
            + b"".join(struct.pack("<BQ", tag, n) for tag, n in actions))


def session(source, actions, counts):
    raw = int.from_bytes(source, "little")
    total = 8 * len(source)
    at = 0
    out = bytearray()
    for tag, n in actions:
        left = total - at
        kind, value, message = 0, 0, b""
        if not 0 <= n <= MAX:
            raise ValueError("count outside usize")
        if tag == 1:
            if n > at:
                raise ValueError("rewind before start")
            kind = 2
            at -= n
            counts["return"] += 1
        elif tag != 0:
            raise ValueError("bad reader action")
        elif n > 64:
            kind = 1
            message = f"Cant serve this request. The reader is limited to 64 bits, requested {n} bits".encode()
            counts["too_many"] += 1
        elif left < n:
            kind = 1
            message = f"Can't read {n} bits, only have {left} bits left".encode()
            counts["short"] += 1
        elif not left:
            raise ValueError("zero read at EOF")
        else:
            counts["reads"] += 1
            if n == 64:
                counts["unaligned64" if at % 8 else "aligned64"] += 1
            if not n:
                counts["zero"] += 1
            value = raw >> at & ((1 << n) - 1)
            at += n
        out += struct.pack("<BQQQI", kind, value, at, total - at, len(message)) + message
    return bytes(out)


def panics():
    yield b"", [(0, 0)], "index out of bounds"
    yield b"x", [(0, 8), (0, 0)], "index out of bounds"
    yield b"abcdefghij", [(0, 64), (0, 16), (0, 0)], "index out of bounds"
    yield b"", [(1, 1)], "Cant return this many bits"
    yield b"abc", [(0, 17), (1, 18)], "Cant return this many bits"
    yield b"X", [(0, 1), (1, MAX)], "Cant return this many bits"


def cases():
    rng = random.Random(0xab3907)
    yield b"", [(0, 1), (0, 65), (0, MAX), (1, 0), (0, 64)]
    for size in (1, 2, 3, 7, 8, 9, 10, 16, 23):
        for source in (bytes(size), b"\xff" * size, bytes(range(1, size + 1)), rng.randbytes(size)):
            for start in range(8):
                actions = [(0, start)]
                for width in [*range(66), 127, 255, 256, 1 << 32, MAX]:
                    actions.append((0, width))
                    if width <= min(64, size * 8 - start):
                        actions.append((1, width))
                yield source, actions
    # Repeated requests across 64-bit boundaries with exact rewinds,
    # including one-bit returns used by FSE probability decoding.
    for size in (1, 7, 8, 9, 15, 16, 17, 33, 257, 1023, 4096):
        for _ in range(12):
            source = rng.randbytes(size)
            pos = 0
            actions = []
            while pos < size * 8:
                n = min(size * 8 - pos, rng.randrange(1, 65))
                actions.append((0, n))
                pos += n
                if n > 1 and rng.randrange(4) == 0:
                    back = rng.choice([1, n // 2])
                    actions.append((1, back))
                    pos -= back
            actions += [(0, 1), (0, 65), (1, pos), (0, 0), (0, 3)]
            yield source, actions


def data(items):
    wire, answers = bytearray(), bytearray()
    counts = Counter()
    for source, ops in items:
        counts["cases"] += 1
        counts["steps"] += len(ops)
        wire += request(source, ops)
        answers += session(source, ops, counts)
    return bytes(wire), bytes(answers), dict(counts, response=sha256(answers).hexdigest())
