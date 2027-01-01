"""Logical history and independent rolling checksums for Inflate's circular window."""
from collections import Counter
from hashlib import sha256
from random import Random
from struct import pack
import zlib


RAW, ADLER, CRC, CLEAR = range(4)


def record(size, have, head, seed, area, steps, counts):
    if (not 0 <= head <= have <= size <= 32768 or (head != have and have < size)
            or (size and size == head) or len(area) < size + 64):
        raise ValueError(("bad initial window", size, have, head, len(area)))
    request = bytearray(pack("<6I", size, have, head, seed, len(area) - size, len(steps)) + area)
    result = bytearray()
    # Interpret the physically stored bytes in order of arrival. Append
    # logically, trim once, and rotate only when recording an observation.
    history = area[head:have] + area[:head]
    physical = bytearray(area)
    crc = 0
    counts["cases"] += 1
    for op, alignment, data in steps:
        if op not in (RAW, ADLER, CRC, CLEAR) or not 0 <= alignment < 32 or (op == CLEAR and data):
            raise ValueError("unexpected window operation")
        n = len(data)
        request.extend(pack("<BBI", op, alignment, n) + data)
        counts["steps"] += 1
        if op == CLEAR:
            head, history = 0, b""
            counts["clear"] += 1
        else:
            counts[("raw", "adler", "crc")[op]] += 1
            counts["empty"] += n == 0
            counts["replaced"] += n >= size
            counts["dropped"] += max(n - size, 0)
            counts["wrapped"] += n < size and head + n > size
            counts["exact_end"] += n < size and head + n == size
            history = (history + data)[-size:] if size else b""
            head = (head + n) % size if n < size else 0
            physical[:len(history)] = history[len(history) - head:] + history[:len(history) - head]
            if op == CRC:
                crc = zlib.crc32(data, crc)
                result.extend(pack("<I", crc))
            elif op == ADLER and data:
                # Empty calls preserve even a non-canonical u32 seed.
                seed = zlib.adler32(data, seed)
        result.extend(pack("<3I", seed, len(history), head) + physical)
    return request, result


def samples(gzip=False):
    rng = Random(68026)
    check = CRC if gzip else ADLER
    seeds = [1, 0, 0xffffffff, 0xfff1fff1, 0xffff0000, 0x0000ffff]
    # Exhaust small legal windows including zero size, partly filled
    # windows and every write offset in a full one.
    for size in range(12):
        for have in range(size + 1):
            starts = range(size) if size and have == size else [have]
            for head in starts:
                for length in range(2 * size + 3):
                    align = (size + have + head + length) % 32
                    seed = seeds[align % len(seeds)]
                    steps = [(check, align, rng.randbytes(length)), (RAW, 31, rng.randbytes(size // 2)),
                             (check, 3, b""), (CLEAR, 0, b""), (check, 17, bytes([255]) * (size + 1))]
                    yield size, have, head, seed, rng.randbytes(size + 64 + align), steps
    # Every source alignment near a SIMD boundary or Adler reduction,
    # one copy with a checksum and one without across the circular end.
    for size in [31, 32, 33, 64, 512, 1024, 4096, 32768]:
        for align in range(32):
            seed = rng.getrandbits(32)
            head = (size - align - 1) % size
            first = size - head
            lengths = [first, size - 1, 2, 31, 32, 33, 5535, 5536, 5551, 5552, 5553, size, 2 * size + 31]
            ops = [(check, align, rng.randbytes(length)) for length in lengths]
            ops.extend([(RAW, align, rng.randbytes(size + 1)), (check, align, bytes([255]) * (size - 1)),
                        (RAW, align, bytes([0x48]) * 16)])
            yield size, size, head, seed, rng.randbytes(size + 64), ops
    for size in (512, 32768):
        for n in ((256 << 10) - 1, 256 << 10, (256 << 10) + 1):
            steps = [(RAW, 7, rng.randbytes(size * 2)), (check, 31, rng.randbytes(n)),
                     (check, 1, rng.randbytes(n)), (check, 0, b"")]
            yield size, 0, 0, 1, bytes([0x37]) * (size + 64), steps


def data(items):
    requests, expected = bytearray(), bytearray()
    counts = Counter()
    for values in items:
        q, a = record(*values, counts)
        requests.extend(q)
        expected.extend(a)
    if not counts["cases"]:
        raise ValueError("no windows")
    return bytes(requests), bytes(expected), dict(**counts, sha256=sha256(expected).hexdigest())
