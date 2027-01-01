"""Independently check a match resumed after filling an output of a chosen length."""
from random import Random
from struct import pack
import zlib

import inflate_match_cases as matches


def samples():
    rng = Random(807713)
    for bits in range(9, 16):
        size = 1 << bits
        for k in (1, 32, 289):
            for d in (1, size - 1, size, size + 1, size + k):
                if d > 32768:
                    continue
                for room in (0, 1, 17, 257):
                    yield matches.Case(bits, rng.randbytes(size + 3), rng.randbytes(k), d, 258, room)
    for length in range(3, 259):
        yield matches.Case(9, rng.randbytes(1021), rng.randbytes(257), 511 + length % 4, length, length // 2)
    # The saved prefix can be several times the window size. Force
    # replacement and Adler reductions over bytes dropped on resumption.
    for d in (1, 31, 32, 33, 257, 512, 513, 1024, 32768):
        for n in (511, 512, 543, 544, 5551, 5552, 5553, 32800):
            yield matches.Case(9, rng.randbytes(537), rng.randbytes(n), min(512 + n, d), 258, 17)
    # Include short histories, every possible residual count, and a
    # corrupted Adler trailer. A lost distance takes precedence on retry.
    for remaining in range(1, 259):
        k = remaining % 259
        history = rng.randbytes(remaining % 41)
        seed = rng.randbytes(k)
        yield matches.Case(9, history, seed, len(history) + k, 258, 258 - remaining, remaining % 3 == 1)
    for room in (0, 1, 31, 32, 257):
        for d in (512, 513):
            yield matches.Case(9, rng.randbytes(513), rng.randbytes(1), d, 258, room, True)


def indexed(case):
    expansion = case.expanded()
    if expansion is None or not 0 <= case.room < case.length:
        raise ValueError("expected a valid interrupted match")
    lost = case.distance > case.size
    suffix = b"" if lost else expansion[case.room:]
    logical = case.history + case.seed + expansion[:case.room] + suffix
    request = pack("<I", zlib.adler32(case.history)) + case.indexed()
    reply = case.expected(260) + case.expected(case.room)
    reply += pack("<BII", 2 if lost else 0, 0, len(suffix)) + suffix + pack("<I", zlib.adler32(logical))
    return request, reply


def data(items):
    # The public decoder also has to match original Rust on all bytes
    # outside the logical end, exact input consumption and the message.
    _, _, streams, counts = matches.data(items)
    request, reply = bytearray(), bytearray()
    for case in items:
        q, r = indexed(case)
        request.extend(q)
        reply.extend(r)
        counts["lost_history"] += case.distance > case.size
        counts["resumed"] += case.distance <= case.size
        counts["replaced"] += len(case.seed) + case.room >= case.size
    return bytes(request), bytes(reply), streams, counts
