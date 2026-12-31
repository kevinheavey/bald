"""Independent plaintext, exact-bound and frame-position controls."""
from collections import Counter
import random
import struct
import subprocess

from ruzstd_inputs import checked

SHARD = bytes.fromhex("28b52ffd0438")
LENGTHS = [0, 1, 3, 4, 16, 31, 32, 33, 127, 128, 239, 240, 241, 255, 256, 257,
           1024, 4095, 4096, 65537, 131071, 131072, 131073, 262144, 262177]


def frame(data):
    result = subprocess.run(["zstd", "-q", "--no-content-size", "--check", "--zstd=wlog=17", "-c"],
                            input=data, check=True, capture_output=True)
    # The CLI minimizes the advertised window for an empty input.
    header = SHARD if data else SHARD[:-1] + b"\0"
    if not result.stdout.startswith(header) or result.stderr:
        raise ValueError("review the Zstd frame settings")
    return result.stdout


def cases():
    root = checked() / "decodecorpus_files"
    files = sorted(root.glob("*.zst"))
    if len(files) != 101:
        raise ValueError("unexpected upstream frame set")
    for path in files:
        encoded = path.read_bytes()
        plain = path.with_suffix("").read_bytes()
        yield 0, len(plain), encoded, 1, plain
        yield 5, len(plain), encoded, 0, plain
    rng = random.Random(2741)
    for size in LENGTHS:
        sample = (b"section_data" + SHARD + rng.randbytes(17))
        for plain in [(sample * (size // len(sample) + 1))[:size], rng.randbytes(size)]:
            encoded = frame(plain)
            yield 0, size, encoded, 1, plain
            yield 1, size, encoded, 0, plain
            yield 1, size + 1, encoded, 3, b""
            if size:
                yield 1, size - 1, encoded, 3, b""
            yield 5, size // 2, encoded, 0, plain[:size // 2 + 1]
            for n in [0, 1, 5, 6, 8, len(encoded) - 4, len(encoded) - 1]:
                yield 2, 0, encoded[:n], 3, b""
            yield 1, size, encoded[:-1], 3, b""
            for count in (1, 2):
                if size:
                    yield 2, 0, encoded * count, 0, struct.pack("<Q", len(encoded))
                else:
                    yield 2, 0, encoded * count, 3, b""
            yield 0, 2 * size, encoded * 2, 1, plain * 2
            for op in (3, 4):
                yield op, 0, plain, 0, None
    # A raw block with the shard prefix inside its payload. The four
    # trailing bytes are only skipped by the frame-size parser.
    for header, payload in [(1 | 8 * len(SHARD), SHARD), (3 | 8 * 255, b"x")]:
        candidate = SHARD + header.to_bytes(3, "little") + payload + bytes(4)
        yield 2, 0, candidate + SHARD, 0, struct.pack("<Q", len(candidate))
    yield 2, 0, SHARD + b"\x07\x00\x00" + bytes(4), 3, b""


def requests(items):
    return b"".join(struct.pack("<BII", op, size, len(data)) + data for op, size, data, _, _ in items)


def validate(items, output):
    total = Counter()
    offset = 0
    for i, (op, n, data, want, expected) in enumerate(items):
        if offset + 5 > len(output):
            raise ValueError(f"missing frame observation {i}")
        status, size = struct.unpack_from("<BI", output, offset)
        offset += 5
        found = output[offset:offset + size]
        if len(found) != size or status != want or (expected is not None and found != expected):
            raise ValueError(f"frame mismatch at {i}, operation {op}, bound {n}, status {status}, size {size}")
        if expected is None:
            if op not in (3, 4):
                raise ValueError(f"no independent answer for {op}")
            decoded = subprocess.run(["zstd", "-qdc"], input=found, capture_output=True, check=True, timeout=30)
            if decoded.stdout != data or decoded.stderr:
                raise ValueError(f"reference decoder rejected encoded result {i}")
        total[op] += 1
        offset += size
    if len(output) != offset:
        raise ValueError("extra frame observations")
    return total
