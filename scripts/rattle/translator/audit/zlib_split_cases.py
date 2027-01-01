"""First-match evidence and valid, exact-limit DEFLATE members for the Bald pool."""
from dataclasses import replace
from struct import pack, iter_unpack
import zlib

from deflate_cases import exact
from miniz_cases import partition
from shard_cases import Case, DECLINED, MARKER, MINIMUM, SHARD, flip, parallel

HEADER = b"\x78\x01"
WINDOW = 2 * SHARD
LIMIT = 1 << 32
OBSERVE = 31


def count(size):
    return (size + SHARD - 1) // SHARD


def positions(size, wire, threads):
    """An independent search, including partial search evidence on a miss."""
    if (threads < 4 or not MINIMUM <= size <= LIMIT or size > 8 * len(wire)
            or len(wire) < 6 or not wire.startswith(HEADER)):
        return None
    start, end = 2, len(wire) - 4
    offsets = []
    for _ in range(1, count(size)):
        at = wire.find(MARKER, start, min(end, start + WINDOW))
        if at < 0:
            break
        offsets.append(at - start)
        start = at + 4
    return offsets


def observations(case):
    offsets = positions(case.size, case.wire, case.threads)
    return Case(case.name + "-positions", OBSERVE, 1, case.size, case.wire,
                b"" if offsets is None else words(offsets), code=DECLINED if offsets is None else 0,
                threads=case.threads)


def words(values):
    return b"".join(pack("<I", x) for x in values)


def request(op, size, wire, offsets=(), threads=4):
    return pack("<IIQII", op, threads, size, len(wire), len(offsets)) + words(offsets) + wire


def split(size, raw, offsets):
    """Use the first raw marker, even if another supplied boundary could decode."""
    n = count(size) - 1
    if len(offsets) < n:
        return None
    parts = []
    start = 0
    for i in range(n):
        pos = raw.find(MARKER, start, start + WINDOW)
        if pos < 0 or offsets[i] != pos - start:
            return None
        parts.append(raw[start:pos + 4])
        start = pos + 4
    if len(raw) - start > WINDOW:
        return None
    return [*parts, raw[start:]]


def layout(parts):
    if parts is None:
        return b"\0"
    return b"\1" + pack("<I", len(parts)) + b"".join(pack("<I", len(p)) + p for p in parts)


def member(case, recorded):
    offsets = [x for x, in iter_unpack("<I", recorded)]
    expected = positions(case.size, case.wire, case.threads)
    if offsets != (expected or []) or case.op != 6 or case.codec != 1 or case.code not in (0, DECLINED):
        raise ValueError(("unexpected search evidence", case.name))
    pieces = None if expected is None else split(case.size, case.wire[2:-4], offsets)
    if pieces is None and not case.code:
        raise ValueError(("unexpected parallel acceptance", case.name))
    cut = layout(pieces) + (case.wire[-4:] if pieces is not None else b"")
    plan, decode = (request(op, case.size, case.wire, offsets, case.threads) for op in (2, 3))
    return plan + decode, cut, pieces


def padded(data, length, last):
    """Choose the wire size independently of the output size.

    Each stored block adds five bytes. A group of one, two or three
    nonfinal empty fixed blocks just before the next stored header adds
    one, two or four bytes after rounding to that header's byte boundary.
    This lets a valid member land on either side of the search limit.
    """
    extra = length - len(data)
    a, b, c = b"\x02", b"\x02\x08", b"\x02\x08\x20\0"
    prefixes = ((), (a,), (b,), (a, b), (c,))[extra % 5]
    blocks = extra // 5 - (not last)
    if not len(prefixes) < blocks <= len(data) or len(data) > 65535 * blocks:
        raise ValueError("unattainable stored piece length")
    raw = bytearray()
    for i in range(blocks):
        start = i * len(data) // blocks
        end = (i + 1) * len(data) // blocks
        if i < len(prefixes):
            raw.extend(prefixes[i])
        n = end - start
        raw.extend(pack("<BHH", int(last and i + 1 == blocks), n, n ^ 65535))
        raw.extend(data[start:end])
    if not last:
        raw.extend(b"\0" + MARKER)
    if len(raw) != length or raw.count(MARKER) != int(not last):
        raise ValueError("unexpected padded search boundary")
    return bytes(raw)


def limits():
    """Exercise exact windows with decodable independent pieces, including
    cases where the only correct path is Bald's original serial fallback.
    """
    plain = b"".join(bytes([65 + i]) * SHARD for i in range(MINIMUM // SHARD))
    parts = partition(plain)
    if any(p.find(MARKER) != len(p) - 4 for p in parts[:-1]):
        raise ValueError("unexpected early marker")
    trailer = pack(">I", zlib.adler32(plain))
    for where, index in [("first", 0), ("interior", 7), ("last", len(parts) - 1), ("ratio", 3)]:
        other = 6 + sum(map(len, parts)) - len(parts[index])
        for delta in ((-1, 0, 1) if where == "ratio" else (-1, 0, 1, 2, 3, 4)):
            length = (MINIMUM // 8 - other if where == "ratio" else WINDOW) + delta
            chunk = plain[index * SHARD:(index + 1) * SHARD]
            piece = padded(chunk, length, index == len(parts) - 1)
            wire = HEADER + b"".join([*parts[:index], piece, *parts[index + 1:]]) + trailer
            if exact(wire, 15) != plain:
                raise ValueError("incorrect window fixture")
            name = f"window-{where}-{delta}"
            good = delta >= 0 if where == "ratio" else delta <= 0
            yield Case(name, 6, 1, len(plain), wire, plain if good else b"", code=0 if good else DECLINED,
                       jobs="complete" if good else "none")
            for op in (0, 1):
                yield Case(f"{name}-fallback-{op}", op, 1, len(plain), wire, plain, jobs="complete" if good else "none")


def streams(encoder, work, frames):
    # Include the release's compressed and stored streams, an embedded
    # false marker, cross-piece history, corrupt and truncated checksums,
    # a missing marker and both LLD and BFD fallback policies.
    for case in parallel(encoder, work, frames):
        if case.codec != 1 or case.op not in (0, 1, 6):
            continue
        if case.name == "zlib-pieces":
            # This header is legal zlib but disqualifies the parallel path.
            changed = b"\x78\x9c" + case.wire[2:]
            if exact(changed, 15) != case.plain:
                raise ValueError("bad alternate compression level")
            yield replace(case, name="level", wire=changed, plain=b"", code=DECLINED, jobs="none")
            yield replace(case, name="level-lld", op=0, wire=changed, jobs="none")
            for offset in (-4, -3, -2):
                yield replace(case, name=f"trailer{offset}", wire=flip(case.wire, offset), plain=b"", code=DECLINED)
            # A second zlib member after the first triggers the size and
            # member policy. LLD stops at one, BFD can consume both.
            tail = b"bald"
            pair = case.wire + zlib.compress(tail)
            yield replace(case, name="pair", wire=pair, size=case.size + 4, plain=b"", code=DECLINED, jobs="reject")
            yield replace(case, name="pair-bfd", op=1, wire=pair, size=case.size + 4, plain=case.plain + tail,
                          jobs="reject")
            yield replace(case, name="pair-lld", op=0, wire=pair, jobs="reject")
        yield case
    yield from limits()


def proposals():
    """Ask about individual hits, including all positions in the short scan."""
    for n in range(33):
        data = b"a" * n + MARKER + b"\0" + MARKER
        for length in range(n, len(data) + 1):
            raw = data[:length]
            for p in (*range(length + 1), 0xffffffff):
                yield request(0, p, raw), bytes([p == raw.find(MARKER)]), "claim"
    for p in (WINDOW - 4, WINDOW - 3, WINDOW - 1, WINDOW):
        data = b"X" * p + MARKER
        for at in (p - 1, p, p + 1):
            yield request(0, at, data), bytes([at == p]), "large"


def partitions():
    for n in (1, SHARD - 1, SHARD, SHARD + 1, 2 * SHARD + 1):
        for raw in (b"", MARKER, b"X" + MARKER * 2, MARKER * 2 + b"Z", b"Y" * WINDOW, b"Y" * (WINDOW + 1)):
            for offsets in ([], [0], [0, 0], [1, 0], [0, 4], [0xffffffff, 0]):
                yield request(1, n, raw, offsets), layout(split(n, raw, offsets)), "tiny"
    # Check every position of the 16 nonfinal pieces. Supply a plausible
    # marker after the first, omit evidence, and try to shift a split.
    plain = MINIMUM + 1
    good = list(range(count(plain) - 1))
    raw = b"".join(b"X" * i + MARKER for i in good) + MARKER
    for i, p in enumerate(good):
        for offsets in (good[:i], good[:i] + [p + 1] + good[i + 1:],
                        good[:i] + [p + 4 + (i + 1 if i + 1 < len(good) else 0)] + good[i + 1:]):
            if split(plain, raw, offsets) is not None:
                raise ValueError("accepted misstated first marker")
            yield request(1, plain, raw, offsets), b"\0", "forged"
    # At 4 GiB, cover all 16,384 cuts without allocating a 4 GiB output.
    offsets = [0] * (count(LIMIT) - 1)
    data = MARKER * len(offsets)
    for hints in (offsets[:-1], offsets, [*offsets, 5]):
        yield request(1, LIMIT, data, hints), layout(split(LIMIT, data, hints)), "limit"
    for size in (0, MINIMUM - 1, MINIMUM, LIMIT, LIMIT + 1, (1 << 64) - 1):
        for wire in (b"", HEADER, HEADER + MARKER[:3], HEADER + MARKER, HEADER + data + MARKER):
            for op in (2, 3):
                yield request(op, size, wire), b"\0", "gate"
