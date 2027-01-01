"""Expected shard and trailer outcomes from the bytes and an independent Adler recurrence."""
from collections import Counter
from hashlib import sha256
from random import Random
import struct
import zlib

from shard_cases import SHARD

BASE = 65521
KERNEL, FAILED, SUMS = range(3)


def joined(sums, length):
    """Follow zip's length for deliberately inconsistent test vectors too."""
    lo, hi = 1, 0
    for word, start in zip(sums, range(0, length, SHARD)):
        n = min(SHARD, length - start)
        a, b = word & 65535, word >> 16
        if not (0 <= a < BASE and 0 <= b < BASE):
            raise ValueError("need a canonical piece checksum")
        lo, hi = (lo + a - 1) % BASE, (hi + b + n * (lo - 1)) % BASE
    return lo | (hi << 16)


def samples():
    rng = Random(3541)
    for n in [0, 1, 2, 15, 16, 31, 32, 33, 5535, 5536, 5537, 5551, 5552, 5553, BASE - 1, BASE, BASE + 1]:
        yield rng.randbytes(n)
    for pieces in (1, 2, 3, 16):
        for tail in (-1, 0, 1):
            yield rng.randbytes(SHARD * pieces + tail)
    yield b"\xff" * (2 * SHARD + 3)
    yield bytes(SHARD * 2 + 19)
    yield rng.randbytes(SHARD * 16 + 9389)
    yield rng.randbytes(SHARD * 65 + 17)


def variants(data):
    sums = [zlib.adler32(data[i:i + SHARD]) for i in range(0, len(data), SHARD)]
    checksum = zlib.adler32(data)
    if checksum != joined(sums, len(data)):
        raise ValueError("independent recurrence disagrees with zlib")
    yield KERNEL, checksum, None, True
    yield SUMS, checksum, sums, True
    yield FAILED, checksum, None, False
    bits = range(32) if len(data) in (0, 32, SHARD + 1, 16 * SHARD + 9389) else (0, 31)
    for i in bits:
        yield KERNEL, checksum ^ (1 << i), None, False
    # If one worker's sum changes with no change to the data, the
    # result must match that fold, even when the trailer is stale.
    for index in sorted({0, len(sums) // 2, len(sums) - 1} if sums else set()):
        for shift in (0, 16):
            wrong = sums.copy()
            old = (wrong[index] >> shift) & 65535
            wrong[index] += ((old + 1) % BASE - old) << shift
            changed = joined(wrong, len(data))
            if changed == checksum:
                raise ValueError("the corrupted sum must change this checksum")
            yield SUMS, checksum, wrong, False
            yield SUMS, changed, wrong, True
    # These vectors cannot result from a successful ordered Rayon
    # collect. Keep their observable zip behavior outside the contract.
    for alt in (sums[::-1], sums[:-1], [], sums + [1]):
        value = joined(alt, len(data))
        yield SUMS, checksum, alt, value == checksum
        if value != checksum:
            yield SUMS, value, alt, True


def data(items):
    request, expected = bytearray(), bytearray()
    counts = Counter()
    for raw in items:
        tests = list(variants(raw))
        counts["buffers"] += 1
        request.extend(struct.pack("<II", len(raw), len(tests)))
        request.extend(raw)
        for mode, check, sums, accepted in tests:
            request.extend(struct.pack(">BI", mode, check))
            if mode == SUMS:
                request.extend(struct.pack("<I", len(sums)))
                for word in sums:
                    request.extend(struct.pack("<I", word))
            counts[("packed", "failed", "supplied")[mode]] += 1
            expected.append(int(accepted))
    if not expected:
        raise ValueError("no shard vectors")
    counts.update(accepted=sum(expected), rejected=expected.count(0))
    info = dict(counts=counts, bytes=len(request), requests=sha256(request).hexdigest(),
                answers=sha256(expected).hexdigest())
    return request, expected, info


def validate(actual, expected):
    if not expected or len(actual) != len(expected):
        raise ValueError(("wrong shard decision count", len(actual), len(expected)))
    for index, (got, want) in enumerate(zip(actual, expected)):
        if got != want:
            raise ValueError(("wrong trailer decision", index, got, want))
