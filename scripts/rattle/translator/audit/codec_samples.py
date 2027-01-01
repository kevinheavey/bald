"""Independent answers for the strictly checked compression fragments."""
from itertools import product
from random import Random
import zlib

import adler_combine
from shard_cases import MAGIC, MINIMUM, SHARD, Frames, encoded, flip, sample

NONE = (1 << 64) - 1


def adler_cases():
    rng = Random(1701)
    base = 65521
    for n in [*range(66), 256, 4096, 5535, 5536, 5537, 5550, 5551, 5552, 5553, 5554, 11088,
              11103, 11104, 11105, 3 * 5552 + 15, 256 << 10, (256 << 10) + 1]:
        for data in (b"\xff" * n, rng.randbytes(n)):
            # For arbitrary 32-bit starting words, the empty case keeps
            # both noncanonical halves. Compute the two mathematical sums
            # independently before reducing to avoid a circular oracle.
            x = sum(data)
            y = sum((n - i) * b for i, b in enumerate(data))
            for seed in [0, 1, 0xfff0fff0, 0xffffffff, rng.getrandbits(32)]:
                a, b = seed & 0xffff, seed >> 16
                checksum = ((b + n * a + y) % base) * 65536 + (a + x) % base if n else seed
                if seed == 1 and zlib.adler32(data) != checksum:
                    raise ValueError("incorrect independent Adler formula")
                yield (0, seed, 0, 0, 0, data), checksum


def block(kind, n, last):
    return ((n << 3) | (kind << 1) | last).to_bytes(3, "little")


def scans():
    """The walker checks framing only. Block bodies and trailers can be opaque."""
    rng = Random(228)
    for n in (0, 1, 3, 255, 256, 8192, 131072, (1 << 21) - 1):
        for kind in range(4):
            body = b"A" if kind == 1 else rng.randbytes(n)
            wire = MAGIC + block(kind, n, 1) + body + b"tail"
            yield wire, len(wire) if kind != 3 else NONE
            for cut in (1, 4, 5):
                yield wire[:-cut], NONE
    raw = block(0, len(MAGIC), 0) + MAGIC
    coded = block(2, 5, 1) + b"coded" + b"1234"
    full = MAGIC + raw + block(1, 2048, 0) + b"!" + coded
    for n in range(len(full)):
        yield full[:n], NONE
    yield full + full, len(full)
    for i in range(len(MAGIC)):
        for bit in range(8):
            yield full[:i] + bytes([full[i] ^ (1 << bit)]) + full[i + 1:], NONE
    for n in [0, 1, 2, 31, 64, 512, 2048]:
        wire = MAGIC + raw * n
        yield wire, NONE
        yield wire + coded + b"!", len(wire + coded)
    for _ in range(512):
        chunks = []
        count = rng.randrange(1, 16)
        for i in range(count):
            kind = rng.randrange(3)
            n = rng.randrange(256)
            chunks.append(block(kind, n, i + 1 == count) + rng.randbytes(n if kind != 1 else 1))
        frame = MAGIC + b"".join(chunks) + rng.randbytes(4)
        yield frame + rng.randbytes(rng.randrange(64)), len(frame)
        yield frame[:rng.randrange(len(frame))], NONE


def partitions():
    """Frame grammar independent of any particular compressed payload."""
    yield 0, b"", []
    yield 1, b"", NONE
    yield 1 << 32, b"", NONE
    rng = Random(2425)
    for count in [1, 2, 3, 15, 16, 17, 65, 256, 16384]:
        frames = []
        for i in range(count):
            tag = i % 3
            size = 0 if count == 16384 else rng.randrange(256)
            prefix = block(1, 400 + i, False) + b"!" if i % 4 == 1 else b""
            body = b"?" if tag == 1 else rng.randbytes(size)
            frames.append(MAGIC + prefix + block(tag, size, True) + body + rng.randbytes(4))
        yield from split_cases(frames, count * SHARD)


def split_cases(frames, size):
    wire = b"".join(frames)
    lengths = list(map(len, frames))
    count = len(frames)
    if not (count - 1) * SHARD < size <= count * SHARD:
        raise ValueError("wrong shard fixture size")
    for n in sorted({size, (count - 1) * SHARD + 1, count * SHARD}):
        yield n, wire, lengths
    for n in [(count - 1) * SHARD, count * SHARD + 1]:
        yield n, wire, NONE
    yield size, wire + b"!", NONE
    yield size, wire + frames[0], NONE
    yield size, wire[:-1], NONE
    for i in sorted({0, count // 2, count - 1}):
        start = sum(lengths[:i])
        # A bad magic or reserved tag invalidates the whole partition.
        yield size, flip(wire, start), NONE
        tag = start + len(MAGIC)
        yield size, wire[:tag] + bytes([wire[tag] | 6]) + wire[tag+1:], NONE
        # This loop deliberately leaves content checks to the decoder.
        yield size, flip(wire, start + lengths[i] - 1), lengths


def actual(work, encoder):
    """Obtain boundaries independently via libzstd and check both compressors' worker settings."""
    oracle = Frames()
    for size in (1, SHARD - 1, SHARD, SHARD + 1, 16 * SHARD + 9389):
        _, _, frames = encoded(encoder, work, sample(size), oracle)
        for frame in frames:
            yield (3, 0, 0, 0, 0, frame), len(frame)
            yield (3, 0, 0, 0, 0, frame[:-1]), NONE
        yield (3, 0, 0, 0, 0, b"".join(frames)), len(frames[0])
        for n, wire, answer in split_cases(frames, size):
            yield (5, n, 0, 0, 0, wire), answer


def cases(work=None, encoder=None):
    yield from adler_cases()
    for a, b, n, wanted in adler_combine.cases():
        yield (1, a, b, n, 0, b""), wanted
    for level in range(256):
        flg = (1 if level <= 1 else 94 if level <= 5 else 156 if level == 6 else 218)
        word = (120 << 8) + flg
        if word % 31:
            raise ValueError("invalid CMF/FLG")
        yield (2, level, 0, 0, 0, b""), word
    for wire, n in scans():
        yield (3, 0, 0, 0, 0, wire), n
    for size in (0, 1, MINIMUM - 1, MINIMUM, MINIMUM + 1, (1 << 32) - 1, 1 << 32, (1 << 32) + 1, NONE):
        edge = (size + 7) // 8
        lengths = {0, max(0, edge - 1), edge, edge + 1, (1 << 61) - 1, 1 << 61, NONE}
        for encoded, need, workers in product(sorted(lengths), (0, 2, 4, NONE), (0, 1, 2, 3, 4, 5, NONE)):
            yes = MINIMUM <= size <= 1 << 32 and workers >= need and size <= encoded * 8
            yield (4, size, encoded, need, workers, b""), size if yes else NONE
    for size, wire, answer in partitions():
        yield (5, size, 0, 0, 0, wire), answer
    if encoder:
        yield from actual(work, encoder)
