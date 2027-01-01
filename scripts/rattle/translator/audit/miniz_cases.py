"""Exercise Bald's exact piece checks, saved bit offsets and ordered result fold."""
from collections import Counter
from dataclasses import dataclass
from random import Random
from struct import pack, unpack_from
import zlib

from deflate_cases import Case, cases, exact
from inflate_match_cases import DISTANCES, LENGTHS, fixed, stored

SHARD = 256 << 10
DONE, MORE_OUTPUT, BOUNDARY = 0, 2, 3
BAD_ADLER = -2
GUARD = 0xA7


@dataclass(frozen=True)
class Trace:
    piece: Case
    padding: int | None = None

    def request(self):
        c = self.piece
        op = 7 if c.operation == 1 else 6
        return Case(op, c.argument, c.data, None).request() + (b"" if op == 7 else c.request())


def matches():
    # One block supplies the exact history required by the second.
    # Exercise both edges of every Huffman length and distance code.
    offsets = sorted(set(DISTANCES) | {d - 1 for d in DISTANCES[1:]} | {32768})
    for d in offsets:
        yield d, 3
        yield d, 258
    for n in range(3, 259):
        yield n % 5 + 1, n


def pair(distance, length):
    seed = Random(distance).randbytes(distance)
    result = seed + (seed * (length // distance + 1))[:length]
    match = fixed(distance, length)
    raw = stored(seed) + match
    if exact(raw, -15) != result:
        raise ValueError("bad match fixture")
    i = max(j for j, base in enumerate(LENGTHS) if base <= length)
    j = max(j for j, base in enumerate(DISTANCES) if base <= distance)
    # Header, length, distance, end-of-block. The eight-bit length
    # codes start at symbol 280. Symbol 285 has no extra bits.
    bits = (3 + (7 if i < 23 else 8) + (0 if length == 258 else max(0, i // 4 - 1))
            + 5 + max(0, j // 2 - 1) + 7)
    if len(match) != (bits + 7) // 8:
        raise ValueError("unexpected match width")
    # Clear BFINAL. Put one bits into the unused MSBs to test whether
    # a saved partial byte survives exactly, even before another call.
    padding = (-bits) % 8
    partial = bytearray(match)
    partial[0] &= 254
    partial[-1] |= 256 - (1 << (8 - padding))
    return raw, stored(seed) + bytes(partial), result, padding


def followed(distance, length, tail):
    """Give the same match extra destination bytes, still with an exact size.
    The final stored block can start in the preceding block's unused bits.
    """
    last, _, data, padding = pair(distance, length)
    prefix = 5 + distance
    bits = 8 * (len(last) - prefix) - padding
    first = int.from_bytes(last[prefix:], "little") & ~1
    final = (first | (1 << bits)).to_bytes((bits + 10) // 8, "little")
    wire = last[:prefix] + final + stored(tail)[1:]
    if exact(wire, -15) != data + tail:
        raise ValueError("wrong stored tail")
    return Case(2, len(data) + len(tail), wire, data + tail)


def paths():
    for distance in (1, 2, 3, 4, 17, 256, 32768):
        for length in (3, 4, 7, 258):
            # One exact fit, the 258/259 byte threshold and an extra
            # tail long enough to enter the fast loop even at length 258.
            for left in (length, 258, 259, 290):
                yield distance, length, left


def path_cases():
    for i, (distance, length, left) in enumerate(paths()):
        if i % 4 == 0:
            last, _, data, _ = pair(distance, length)
            yield Case(2, len(data), last, data)
        else:
            yield followed(distance, length, bytes(j % 251 for j in range(left - length)))


def traces():
    for c in path_cases():
        yield Trace(c)
    for c in cases():
        if c.operation in (2, 3):
            yield Trace(c)
    for d, n in matches():
        last, other, data, padding = pair(d, n)
        size = len(data)
        yield Trace(Case(2, size, last, data))
        yield Trace(Case(3, size, other, data if padding == 0 else None), padding)
        yield Trace(Case(2, size, last[:-1], None))
        yield Trace(Case(2, size - 1, last, None))
        yield Trace(Case(2, size, last + b"\x00", None))
        if n == 3:
            # An otherwise identical match with one missing history byte.
            short = stored(data[:d - 1]) + fixed(d, n)
            yield Trace(Case(2, size - 1, short, None))
            yield Trace(Case(2, size, other, None))
            yield Trace(Case(3, size, last, None))
        if d in (1, 2, 3, 4, 5, 32768):
            trailer = pack(">I", zlib.adler32(data))
            wrapped = b"\x78\x01" + last + trailer
            yield Trace(Case(1, size, wrapped, data))
            yield Trace(Case(1, size, wrapped[:-1] + bytes([wrapped[-1] ^ 1]), None))
            for cut in range(1, 5):
                yield Trace(Case(1, size, wrapped[:-cut], None))


def record(answers, offset):
    status, size = unpack_from("<BI", answers, offset)
    end = offset + 5 + size
    if end > len(answers):
        raise ValueError("short output")
    return status, answers[offset + 5:end], end


def inspect(case, log, output, stats):
    c = case.piece
    wrapped = c.operation == 1
    read = written = index = 0
    padding = None
    if len(output) != c.argument + 2 or output[0] != GUARD or output[-1] != GUARD:
        raise ValueError("overwrote output guards")
    while True:
        status, used, produced = unpack_from("<bII", log, index)
        index += 9
        stats["calls"] += 1
        stats[f"status.{status}"] += 1
        read += used
        written += produced
        if (read > len(c.data) or written > c.argument or status not in (-4, -1, BAD_ADLER, DONE, MORE_OUTPUT, BOUNDARY)):
            raise ValueError(("invalid progress", read, written, status))
        if not used:
            stats["zero"] += 1
        if status != BOUNDARY:
            break
        padding, bits, cmf, flg, checksum = unpack_from("<BBIII", log, index)
        index += 14
        stats[f"remaining.{padding}"] += 1
        expected = zlib.adler32(output[1:1 + written]) if wrapped else 1
        if ((cmf, flg) != (tuple(c.data[:2]) if wrapped else (0, 0)) or checksum != expected
                or padding > 7 or not read or bits != c.data[read - 1] >> (8 - padding)):
            raise ValueError(("bad block state", read, padding, bits, cmf, flg, checksum, expected))
        if not used or read == len(c.data):
            break
        stats["resumes"] += 1
    if index != len(log) or (case.padding is not None and (status != BOUNDARY or padding != case.padding)):
        raise ValueError(("wrong boundary", index, status, padding, case.padding))
    if read < len(c.data):
        stats["leftover"] += 1
    complete = (status == BOUNDARY and padding == 0) if c.operation == 3 else status == DONE
    ok = used > 0 and read == len(c.data) and complete and written == c.argument
    if ok != (c.expected is not None) or (ok and c.expected != output[1:-1]):
        raise ValueError(("bad final state", status, used, read, len(c.data), written, c.argument, c.operation))
    if wrapped and c.expected is None and len(c.data) >= 6 and status == BAD_ADLER:
        if zlib.adler32(output[1:1 + written]) == int.from_bytes(c.data[-4:], "big"):
            raise ValueError("unexpected Adler mismatch")
    return ok


def validate(samples, answers):
    stats = Counter()
    offset = 0
    for i, case in enumerate(samples):
        c = case.piece
        status, log, end = record(answers, offset)
        after = end + c.argument + 2
        output = answers[end:after]
        duplicate = after + after - offset
        if status or answers[offset:after] != answers[after:duplicate]:
            raise ValueError(("in-place and restored calls differ", i))
        offset = duplicate
        try:
            ok = inspect(case, log, output, stats)
        except ValueError as error:
            raise ValueError((i, c.operation, c.argument, len(c.data))) from error
        if c.operation == 1:
            stats["wrapped"] += 1
            continue
        stats["accepted" if ok else "rejected"] += 1
        status, result, offset = record(answers, offset)
        if status != int(not ok) or output[1:-1] != result:
            raise ValueError(("different block decision or bytes", i))
        if ok:
            if answers[offset:offset + 4] != pack("<I", zlib.adler32(result)):
                raise ValueError(("bad Adler", i))
            offset += 4
    if offset != len(answers):
        raise ValueError("trailing progress log")
    return stats


def partition(plain):
    stream = zlib.compressobj(1, wbits=-15)
    parts = []
    for i in range(0, len(plain), SHARD):
        flush = zlib.Z_FINISH if i + SHARD >= len(plain) else zlib.Z_FULL_FLUSH
        parts.append(stream.compress(plain[i:i + SHARD]) + stream.flush(flush))
    if exact(b"".join(parts), -15) != plain:
        raise ValueError("bad independent stream")
    return parts


def joined():
    def item(parts, size, checksum, expected=None):
        wire = b"".join(pack("<I", len(part)) + part for part in parts) + pack(">I", checksum)
        return Case(8, size, wire, expected)

    rng = Random(0xC05)
    # Include the empty fold as a control. The release guard runs
    # earlier, before this projection of already separated pieces.
    yield item([], 0, 1, b"")
    yield item([], 0, 0)
    for size in (1, 31, 32, 5552, SHARD - 1, SHARD, SHARD + 1, 2 * SHARD, 2 * SHARD + 1,
                 3 * SHARD - 1, 16 * SHARD + 37):
        # Unequal distributions force distinct per-piece checksums.
        plain = bytes(i // SHARD + (i % 73) for i in range(size)) if size > SHARD else rng.randbytes(size)
        parts = partition(plain)
        checksum = zlib.adler32(plain)
        yield item(parts, size, checksum, plain)
        yield item(parts, size, checksum ^ 1)
        yield item(parts, size, checksum ^ (1 << 31))
        yield item(parts, size + 1, checksum)
        yield item(parts, size - 1, checksum)
        yield item(parts[:-1], size, checksum)
        yield item(parts + [b""], size, checksum)
        yield item(parts[:-1] + [parts[-1][:-1]], size, checksum)
        yield item(parts[:-1] + [parts[-1] + b"x"], size, checksum)
        if len(parts) > 1:
            for i in range(len(parts)):
                yield item(parts[:i] + [b""] + parts[i + 1:], size, checksum)
            yield item(parts[::-1], size, checksum)
        if len(parts) > 2:
            swapped = [parts[1], parts[0], *parts[2:]]
            other = plain[SHARD:2 * SHARD] + plain[:SHARD] + plain[2 * SHARD:]
            other_sum = zlib.adler32(other)
            if checksum == other_sum:
                raise ValueError("ambiguous ordered fixture")
            yield item(swapped, size, checksum)
            yield item(swapped, size, other_sum, other)


def decisions(samples, answers):
    offset = 0
    stats = Counter()
    for i, c in enumerate(samples):
        status, data, offset = record(answers, offset)
        if (status, data) != ((1, b"") if c.expected is None else (0, c.expected)):
            raise ValueError(("wrong checksum decision", i, c.argument, status, len(data)))
        stats["accepted" if status == 0 else "rejected"] += 1
    if offset != len(answers):
        raise ValueError("trailing decisions")
    return stats
