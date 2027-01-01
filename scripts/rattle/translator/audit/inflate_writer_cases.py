"""Independent periodic-match and full-allocation model for the selected inflate writer."""
from collections import Counter
from hashlib import sha256
from random import Random
from struct import pack

PUSH, EXTEND, MATCH, WINDOW = range(4)
# Force each private width, the unchunked inflateBack variant and both
# production dispatches (runtime and statically selected AVX2).
BACK, DISPATCH, AVX2 = range(3)
WIDTHS = (BACK, DISPATCH, AVX2, 8, 16, 32)
LENGTHS = (0, 1, 2, 3, 7, 8, 9, 15, 16, 17, 23, 24, 30, 31, 32, 33, 47, 48, 49, 63, 64, 65, 129, 257, 258)


def width(kind):
    return 32 if kind in (DISPATCH, AVX2) else kind


def apply(buf, p, history, op, size, arg, n, stats):
    w = width(size)
    left = len(buf) - p
    if not 0 <= n <= left or size not in WIDTHS:
        raise ValueError("invalid capacity or instruction")
    physical = n
    if op == PUSH and n == 1:
        out = bytes([arg])
    elif op == MATCH and 0 < arg <= p:
        if w and n <= arg and n + w < left:
            physical = (n + w - 1) // w * w
        if arg < n:
            stats["overlaps"] += 1
        if arg < physical and n <= arg:
            stats["reads_spare" if arg < w else "reads_previous_chunk"] += 1
        # A vector which contains its destination snapshots the old spare
        # bytes. All other logical and speculative bytes follow the period.
        if n <= arg < w:
            out = buf[p - arg:p - arg + physical]
        else:
            period = buf[p - arg:p]
            out = (period * ((physical + arg - 1) // arg))[:physical]
    elif op in (WINDOW, EXTEND) and 0 <= arg <= arg + n <= len(history) - 64:
        if op == WINDOW and w and n + w <= left:
            physical = (n + w - 1) // w * w
        if arg + physical > len(history) - 64:
            stats["reads_padding"] += 1
        out = history[arg:arg + physical]
    else:
        raise ValueError("invalid operation or history")
    if len(out) != physical or not n <= physical <= left:
        raise ValueError("bad modeled span")
    if physical > n:
        stats["overcopy"] += 1
    if n == 0:
        stats["zero"] += 1
    buf[p:p + physical] = out
    return p + n


def run(buf, filled, history, steps, stats):
    state = bytearray(buf)
    output = bytearray()
    for op, size, arg, n in steps:
        filled = apply(state, filled, history, op, size, arg, n, stats)
        output.extend(pack("<IIB", filled, len(state) - filled, filled == len(state)))
    output.extend(state)
    return output


def samples():
    rng = Random(0xDE71A7E)

    def case(group, start, size, room, pad, steps):
        return (group, rng.randbytes(start + room), start, rng.randbytes(size + 64), pad, steps)

    for kind in WIDTHS:
        w = width(kind)
        for n in LENGTHS:
            distances = {1, 2, 3, 7, 8, 9, 15, 16, 17, 31, 32, 33, 259, max(1, n - 1), max(1, n), n + 1}
            for extra in sorted({0, 1, max(0, w - 1), w, w + 1, w + 13}):
                for dist in sorted(distances):
                    start = dist + rng.randrange(32)
                    yield case("match", start, 0, n + extra, rng.randrange(32), [(MATCH, kind, dist, n)])
                for src in (0, 512 - n, 499 - n):
                    yield case("window", rng.randrange(32), 512, n + extra, rng.randrange(32),
                               [(WINDOW, kind, src, n)])
        for i in range(32):
            yield case("alignment", 97, 512, 158, i, [(MATCH, kind, 69, 63), (WINDOW, kind, i, 47)])
        yield case("empty", 0, 512, 0, 0, [(WINDOW, kind, 512, 0), (EXTEND, 0, 512, 0)])
        # One independent 256 KiB piece. Exercise maximum distance,
        # overlapping runs, a real 32 KiB window and a partial final match.
        steps = [(WINDOW, kind, 0, 32768)]
        cursor = 32768
        while cursor < 262144:
            n = min(258, 262144 - cursor)
            dist = (1, 32768, 2, 31, 256, 257, 258, 259, 4095)[len(steps) % 9]
            steps.append((MATCH, kind, dist, n))
            cursor += n
        yield case("shard", 0, 32768, 262144, 13, steps)

    for _ in range(1000):
        start = rng.randrange(129)
        room = rng.randrange(257, 2049)
        cursor = start
        steps = []
        while cursor < start + room:
            op = rng.choice((PUSH, EXTEND, WINDOW, MATCH, MATCH)) if cursor else PUSH
            n = 1 if op == PUSH else rng.randrange(1, min(258, start + room - cursor) + 1)
            if op == PUSH:
                arg = rng.randrange(256)
            elif op == MATCH:
                arg = rng.randrange(1, min(cursor, 32768) + 1)
            else:
                arg = rng.randrange(513 - n)
            steps.append((op, rng.choice(WIDTHS), arg, n))
            cursor += n
        yield case("sequence", start, 512, room, rng.randrange(32), steps)


def data(cases):
    stats = Counter()
    records = bytearray()
    expected = bytearray()
    for group, raw, filled, window, pad, steps in cases:
        stats["cases"] += 1
        stats[group + "_cases"] += 1
        stats["steps"] += len(steps)
        records.extend(pack("<5I", len(raw), filled, len(window) - 64, pad, len(steps)))
        records.extend(raw)
        records.extend(window)
        for step in steps:
            records.extend(pack("<BBII", *step))
        expected.extend(run(raw, filled, window, steps, stats))
    stats["size"] = len(expected)
    return bytes(records), bytes(expected), dict(stats, inputs=sha256(records).hexdigest(),
                                                 answers=sha256(expected).hexdigest())
