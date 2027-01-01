"""Observe BFD at decoder boundaries, including the exact spare bytes left for a retry."""
from dataclasses import dataclass, replace
from random import Random
from struct import Struct, pack
import zlib

from inflate_header_cases import Member
from inflate_header_members import header
from shard_cases import Case, HEADER, LITERAL, SHARD, flip


BAD = "invalid or truncated zlib stream"
LIMIT = "implausible decompressed size"
SHORT = "decompressed size does not match header"
OBSERVE = 32
EVENT = Struct("<BB4QII")
NATIVE, FAST, MINIZ = range(3)
SKIP = (255, 0, 0)


def singleton(width, distance, size=4096):
    # The final block carries just EOB and no matches. Widths over one for
    # a single symbol are rejected by both selected Rust decoders.
    lit = (0,) * 256 + (1 if distance else width,)
    dist = (width,) if distance else (0,)
    w = header(lit, dist, compact=True)
    w.put(0, lit[-1])
    seed = Random(312).randbytes(size)
    return Member("single-" + ("dist-" if distance else "lit-") + str(width), w.build(), b"", seed)


def retry_cases():
    rand = Random(7746)
    empty = zlib.compress(b"")
    lead = zlib.compress(b"X")
    suffix = flip(zlib.compress(b"not part of the output"))

    def good(name, wire, plain):
        return Case(name, 3, 1, len(plain), wire, plain)

    def bad(name, wire, size, why=BAD):
        return Case(name, 3, 1, size, wire, code=LITERAL, message=why)

    yield good("zero-first", empty + suffix, b"")
    yield good("only-empty", empty * 5, b"")
    yield good("many-empty", empty * 1024 + lead + suffix, b"X")
    yield bad("empty-mismatch", empty * 1024, 1, SHORT)
    yield bad("trailing-empty-cut", empty * 16 + empty[:-1], 1)
    yield bad("whole-ignored", lead + empty, 0)
    for n in (0, 1, 3, 4, 8, 32):
        body = b"\0" * n
        limit = 1032 * n + 64
        yield bad(f"limit-{n}", body, limit)
        yield bad(f"beyond-{n}", body, limit + 1, LIMIT)
    yield bad("largest-size", lead, (1 << 64) - 1, LIMIT)

    for n in (4095, 4096, 4097, SHARD - 1, SHARD, SHARD + 1):
        plain = rand.randbytes(n)
        z = zlib.compress(plain)
        joined = lead + empty + z
        expected = b"X" + plain
        yield good(f"whole-{n}", z + suffix, plain)
        yield good(f"retry-{n}", joined + suffix, expected)
        yield good(f"remainder-{n}", z + lead + suffix, plain + b"X")
        yield bad(f"retry-bad-{n}", flip(joined), n + 1)
        yield bad(f"retry-cut-{n}", joined[:-1], n + 1)
        yield bad(f"retry-small-{n}", joined, n)
        yield bad(f"retry-large-{n}", joined, n + 2, SHORT)
    # Leading empty members force the native decoder to report zero
    # output and leave all input available for the BFD loop.
    for width in range(1, 16):
        for distance in (True, False):
            item = singleton(width, distance)
            wire = empty + item.member
            if width == 1:
                yield good(item.name, wire, item.seed)
            else:
                yield bad(item.name, wire, len(item.seed))
    for n in (4095, 4096, 4097):
        dictionary = rand.randbytes(n)
        enc = zlib.compressobj(wbits=15, zdict=dictionary)
        z = enc.compress(dictionary) + enc.flush()
        yield bad(f"dict-{n}", z, n)
        yield bad(f"retry-dict-{n}", lead + z, n + 1)

    plain = b"abcdefghi" * 512
    full = zlib.compress(plain)
    for n in range(len(full)):
        yield bad(f"first-cut-{n}", full[:n], len(plain), LIMIT if n * 1032 + 64 < len(plain) else BAD)
        yield bad(f"second-cut-{n}", lead + full[:n], 1 + len(plain), BAD if n else SHORT)
    for i in range(32):
        corrupt = bytearray(full)
        corrupt[-4 + i // 8] ^= 1 << (i % 8)
        yield bad(f"adler-{i}", bytes(corrupt), len(plain))
    yield bad("header-check", flip(full, 1), len(plain))
    yield bad("reserved-block", b"\x78\x01\x07\0\0\0\1", 4096)
    yield bad("stored-length", b"\x78\x01\x01\x06\0\0\0payload", 4096)


class Observed(Case):
    """Same return and diagnostic as the original query, plus a decoder log."""

    def validate(self, header, output):
        super().validate(header, self.plain)
        if bool(output) != (self.message != LIMIT):
            raise ValueError((self.name, "wrong allocation guard"))


def observation(case):
    if case.op != 3 or case.codec != 1:
        raise ValueError("expected BFD zlib case")
    return Observed(**vars(replace(case, op=OBSERVE, name=case.name + "-observe")))


@dataclass(frozen=True)
class Call:
    kind: int
    status: int
    available: int
    used: int
    made: int
    dictionary: int
    message: bytes | None
    out: bytes

    def pack(self):
        return pack("<BQQ", self.status, self.used, self.made) + self.out


def decode(log):
    while log:
        kind, status, available, room, used, made, dictionary, k = EVENT.unpack_from(log)
        pos = EVENT.size
        message = log[pos:pos + k - 1] if k else None
        pos += max(k - 1, 0)
        out = log[pos:pos + room]
        if (kind > MINIZ or status > [2, 6, 6][kind] or len(out) != room or used > available or made > room
                or (kind == NATIVE and (used or (status and made)))
                or (kind != FAST and message is not None) or (dictionary and (kind, status) != (FAST, 3))):
            raise ValueError(("invalid decoder record", kind, status, room, used, made, k))
        yield Call(kind, status, available, used, made, dictionary, message, out)
        log = log[pos + room:]


def check_success(case, p, call):
    # libdeflate does not return an input cursor. Validate the first
    # member's actual end and require it from both Rust decoders.
    obj = zlib.decompressobj()
    data = case.wire[p:]
    try:
        plain = obj.decompress(data, len(call.out) + 1)
    except zlib.error as exc:
        raise ValueError((case.name, "invalid completed member", p)) from exc
    if (not obj.eof or call.made != len(plain) or plain != call.out[:call.made]
            or (call.kind != NATIVE and call.used != len(data) - len(obj.unused_data))):
        raise ValueError((case.name, "wrong completed member", p, call.used, call.made))


DECISION = Struct("<BQQQ")


def checked(case, log, reply, output):
    calls = list(decode(log))
    events = iter(calls)
    external, internal = bytearray(), bytearray()
    p = q = rounds = 0
    size = case.size
    data = bytearray()

    def take(kind):
        item = next(events, None)
        if (item is None or (item.kind, item.available, len(item.out)) != (kind, len(case.wire) - p, size - q)):
            raise ValueError((case.name, "unexpected decoder or cursor", kind, p, q))
        if (kind, item.status) == (FAST, 3) and item.dictionary != int.from_bytes(case.wire[p + 2:p + 6], "big"):
            raise ValueError((case.name, "dictionary ID"))
        (internal if kind == MINIZ else external).extend(item.pack())
        return item

    if size > len(case.wire) * 1032 + 64:
        code = 1
    else:
        accepted = False
        if size >= 4096:
            first = take(NATIVE)
            if first.status == 0:
                check_success(case, p, first)
                if first.made == size:
                    q = size
                    data.extend(first.out)
                    accepted = True
        if not accepted:
            while True:
                rounds += 1
                call = take(FAST) if size - q >= 4096 else None
                if call is None or call.status != 2 or not call.used:
                    call = take(MINIZ)
                    if call.status != 4 or not call.used:
                        break
                check_success(case, p, call)
                p += call.used
                q += call.made
                data.extend(call.out[:call.made])
                if q == size or p == len(case.wire):
                    accepted = True
                    break
        code = (0 if q == size else 3) if accepted else 2

    message = ["", LIMIT, BAD, SHORT][code]
    if (next(events, None) is not None or reply[HEADER.size:] != message.encode() or reply[0] != (LITERAL if code else 0)
            or (not code and data != output) or (code and output)):
        raise ValueError((case.name, "different decision", code, p, q, rounds))
    query = pack("<BQQ", 1, size, len(case.wire)) + case.wire + pack("<Q", len(external)) + external
    expected = internal + DECISION.pack(code, p, q, rounds) + output
    return query, expected, calls, (code, p, q, rounds)


def gates():
    # Exercise saturation at the u64 boundary without allocating the
    # hypothetical input or destination.
    top = (1 << 64) - 1
    for n in [0, 1, 3, 4, 65536, *range(top // 1032 - 2, top // 1032 + 3), top]:
        edge = min(n * 1032 + 64, top)
        for size in sorted({0, 1, 4095, 4096, 4097, edge - 1, edge, min(edge + 1, top), top}):
            for ok, made in [(0, size), (1, size), (1, max(size - 1, 0)), (1, min(size + 1, top))]:
                yield (pack("<BQQBQ", 0, size, n, ok, made),
                       bytes([size <= n * 1032 + 64, bool(size >= 4096 and ok and made == size)]))


def simulate(size, n, native, rows):
    p = q = k = 0
    if size > n * 1032 + 64:
        return 1, 0, 0, 0
    if size >= 4096 and native == size:
        return 0, 0, size, 0
    for z, m in rows:
        k += 1
        want = size - q >= 4096
        final = want and z[0] == 2 and z[1] > 0
        if want != (z[0] != 255) or final != (m[0] == 255):
            return 4, p, q, k
        if not final and (m[0] != 4 or m[1] == 0):
            return 2, p, q, k
        _, used, made = z if final else m
        if p + used > n or q + made > size:
            return 4, p, q, k
        p += used
        q += made
        if q == size or p == n:
            return (0 if q == size else 3), p, q, k
    return 4, p, q, k


def rows():
    # These are policy probes with untrusted counts. Their input length
    # is real but the bodies are deliberately not decoder fixtures.
    top = (1 << 64) - 1
    for room in (0, 1, 4095, 4096, 4097, SHARD):
        n = 300
        data = bytes(n)
        for z in [SKIP, (2, 0, room), (2, n, 0), (2, 1, room), (2, 1, room + 1), (2, n + 1, 0), (2, top, top),
                  *((c, n, room) for c in (0, 1, 3, 4, 5, 6))]:
            for m in [SKIP, (4, 0, room), (4, n, 0), (4, 1, room), (4, 1, room + 1), (4, n + 1, 0), (4, top, top),
                      *((c, n, room) for c in (0, 1, 2, 3, 5, 6))]:
                yield room, data, None, [(z, m)]
    rng = Random(536)
    for i in range(8192):
        n = rng.randrange(16, 200)
        data = bytes(n)
        size = rng.choice([4096, 8192, 12288, 16384, rng.randrange(16384)])
        native = rng.choice([None, size, rng.randrange(size + 1)]) if i % 4 == 0 else None
        trials = []
        p = q = 0
        for j in range(rng.randrange(18)):
            room = size - q
            used = min(n - p, rng.randrange(1, 8))
            made = rng.choice([0, min(1, room), rng.randrange(room + 1), max(room - 4096, 0)])
            z = m = SKIP
            if room >= 4096:
                z = rng.choice([(2, used, made), (2, 0, 0), (1, n - p, room), (5, used, made)])
            if z[0] != 2 or not z[1]:
                m = (4, used, made)
            trials.append((z, m))
            p += used
            q += made
            if p == n or q == size:
                break
        if i % 2:
            trials.append((SKIP, (rng.randrange(8), n - p, size - q)))
        yield size, data, native, trials


def proposals():
    for size, data, native, trials in rows():
        header = pack("<BQQ", 2, size, len(data)) + data + pack("<BQQ", native is not None, native or 0, len(trials))
        events = b"".join(pack("<BQQ", *item) for row in trials for item in row)
        yield header + events, DECISION.pack(*simulate(size, len(data), native, trials))


def blocks():
    from inflate_header_members import maximum
    from inflate_payload_inputs import members

    lead = zlib.compress(b"")
    # Move the fast reader through all possible residues before and
    # between the two unrolled symbol groups in actual concatenations.
    for item in [maximum(False), maximum(True), *members()]:
        data = item.seed + item.data
        yield Case("block-" + item.name, 3, 1, len(data), lead + item.wire, data)
        yield Case("checksum-" + item.name, 3, 1, len(data), lead + flip(item.member),
                   code=LITERAL, message=BAD)
