"""Adler inputs spanning the AVX2 loop, carry, reduction and tail boundaries."""
from hashlib import sha256
from random import Random
from struct import pack, unpack_from
import zlib

STEP = (5552 // 32) * 32


def answer(seed, data, count):
    if not data:
        return seed
    if count == 1:
        upper = sum((len(data) - i) * b for i, b in enumerate(data))
        lo = (seed & 65535) + sum(data)
        hi = (seed >> 16) + len(data) * (seed & 65535) + upper
        value = (hi % 65521) * 65536 + lo % 65521
        if value != zlib.adler32(data, seed):
            raise ValueError("independent Adler check disagrees")
        return value
    for _ in range(count):
        seed = zlib.adler32(data, seed)
    return seed


def samples():
    rng = Random(9351)
    # Force the prefix and suffix lengths independently, before and
    # after at least one full vector. Include the no-vector case.
    for blocks in (0, 1, 2, STEP // 32, STEP // 32 + 1):
        for prefix in range(32):
            for tail in range(32):
                seed = rng.choice([0, 1, 0xfff0_fff0, 0xffff_ffff, rng.getrandbits(32)])
                n = prefix + 32 * blocks + tail
                yield seed, rng.randbytes(n), -prefix % 32, 1
    # All-255 inputs maximize both accumulators. Vary all alignments
    # when there are too few bytes for a first full vector.
    for n in [*range(66), STEP - 1, STEP, STEP + 1, 5551, 5552, 5553, STEP * 2, STEP * 2 + 32]:
        for align in range(32):
            yield 0xffff_ffff, b"\xff" * n, align, 1
    # A nonzero byte at every lane exposes permuted or reversed weights.
    for pos in range(96):
        yield 1, b"\0" * pos + b"\xff" + b"\0" * (95 - pos), 0, 1
    for n in (262143, 262144, 262145, 1048576, 4194311):
        for align in (0, 1, 17, 31):
            yield rng.getrandbits(32), rng.randbytes(n), align, 1
    for length in (0, 1, 31, 32, 33, 64, 5552, 65536, 262144):
        for count in (2, 9):
            yield 1, rng.randbytes(length), 5, count


def data(rows):
    requests, replies = bytearray(), bytearray()
    for seed, raw, align, count in rows:
        if not 0 <= align < 32 or count < 1:
            raise ValueError("bad alignment or count")
        requests.extend(pack("<4I", len(raw), seed, align, count))
        requests.extend(raw)
        replies.extend(pack("<I", answer(seed, raw, count)))
    if not replies:
        raise ValueError("empty comparison")
    return bytes(requests), bytes(replies)


def validate(actual, expected):
    if len(actual) != len(expected):
        raise ValueError("wrong Adler reply length")
    if actual != expected:
        at = next(i for i, (a, b) in enumerate(zip(actual, expected, strict=True)) if a != b) // 4
        raise ValueError(("wrong Adler checksum", at, unpack_from("<I", actual, 4 * at), unpack_from("<I", expected, 4 * at)))


def identity(requests, answers):
    return dict(cases=len(answers) // 4, input_bytes=len(requests), input_sha256=sha256(requests).hexdigest(),
                output_sha256=sha256(answers).hexdigest())
