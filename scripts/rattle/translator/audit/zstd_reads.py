"""Independent check of Rust 1.100's Take<StreamingDecoder> reads and vector growth."""
from struct import Struct, pack, unpack_from


CUT = Struct("<QQ")
READ = Struct("<QQQ")
FAILURE = (1 << 64) - 1
PROBE = 32


def parse(data, at, n):
    if at + n * CUT.size + 8 > len(data):
        raise ValueError("truncated frame offsets")
    cuts = [CUT.unpack_from(data, at + CUT.size * i) for i in range(n)]
    at += n * CUT.size
    count, = unpack_from("<Q", data, at)
    at += 8
    if at + count * READ.size > len(data):
        raise ValueError("truncated decoder reads")
    reads = [READ.unpack_from(data, at + READ.size * i) for i in range(count)]
    return cuts, reads, at + count * READ.size


def reserve(capacity, requested):
    return capacity if requested <= capacity else max(8, capacity * 2, requested)


def frame(n, capacity, limit, rest, calls):
    """Reconstruct the append policy, counting even implicit Take EOFs.

    The inherited Read::read_buf initializes the full offered slice,
    including the tail if Take shortened it. A failing ruzstd read
    returns no bytes. Earlier successful reads are retained.
    """
    initial = capacity
    maximum = 8192
    init = n
    left = limit
    i = 0
    failed = False
    while True:
        probe = capacity - n < PROBE and capacity == initial
        if probe:
            room = PROBE
        else:
            if capacity - n < PROBE:
                capacity = reserve(capacity, n + PROBE)
                init = n
            room = init - n if init > n + PROBE else min(maximum, capacity - n)
            init = n + room
        if not left:
            break
        if i == len(calls):
            raise ValueError("missing read")
        want, got, after = calls[i]
        if want != min(room, left) or after > rest or (got != FAILURE and got > want):
            raise ValueError(("bad read", n, capacity, left, room, calls[i], rest))
        i += 1
        rest = after
        if got == FAILURE or got == 0:
            failed = got == FAILURE
            break
        left -= got
        n += got
        if probe:
            capacity = reserve(capacity, n)
            init = n
        elif got == maximum:
            maximum *= 2
    if i != len(calls):
        raise ValueError("extra decoder read")
    return n, capacity, rest, failed


def check(n, rows, cuts, reads):
    i = pos = made = capacity = 0
    for row, (stop, cap) in zip(rows, cuts, strict=True):
        code, end, written, limit = row
        if not i <= stop <= len(reads):
            raise ValueError("bad decoder read indices")
        if code in (3, 5):
            if i != stop or cap != capacity or written != made:
                raise ValueError("unexpected read on skip or init failure")
        elif code in (4, 6):
            seen = frame(made, capacity, limit, n - pos, reads[i:stop])
            if seen != (written, cap, n - end, code == 4):
                raise ValueError(("frame read sequence", row, cap, seen))
        else:
            raise ValueError("unknown observed frame step")
        i, pos, made, capacity = stop, end, written, cap
    if i != len(reads):
        raise ValueError("unclaimed reads")


def proposals():
    largest = (1 << 64) - 1
    for spare in (0, 1, 31, 32, 33, 8191, 8192, 8193, largest):
        for first in (0, 1):
            kind = (1 if first else 2) if spare < PROBE else 0
            for kept in sorted({0, 31, 32, 33, 8192, spare, largest}):
                for ceiling in (0, 1, 32, 8192, largest // 2, 1 << 63, largest):
                    count = kept if kept > PROBE else min(spare, ceiling)
                    for got in sorted({0, max(ceiling - 1, 0), ceiling, min(ceiling + 1, largest), largest}):
                        next_size = min(largest, ceiling * 2) if got == ceiling else ceiling
                        yield (pack("<BQQBQQQ", 4, spare, 0, first, kept, ceiling, got),
                               pack("<BQQ", kind, count, next_size))
