"""Single-member allocation and fallback at exact and excessive section sizes."""
from dataclasses import replace
from itertools import chain
from random import Random
from struct import Struct, pack
import zlib

from shard_cases import Case, HEADER, OWNED, SHARD, flip
import zlib_member_cases as bfd


OBSERVE = 33
MAX = 1 << 32
GATE, NATIVE, FAST, MINIZ = range(4)
QUERY = Struct("<BQQBQBQQ")
MESSAGES = (
    "Truncated input stream", "Invalid output buffer size", "Adler32 checksum mismatch", "Invalid input data", "",
    "Truncated input stream", "Output size exceeded the specified limit",
)


def candidate(name, size, wire):
    """First completed member only. Pin the dependency wording by its
    status below, including failures after the full output was produced.
    """
    c = Case(name, 2, 1, size, wire)
    if size > MAX:
        return replace(c, code=OWNED, message=f"implausible decompressed size {size}")
    obj = zlib.decompressobj()
    try:
        data = obj.decompress(wire, min(size + 1, (8 << 20)))
    except zlib.error:
        return replace(c, code=OWNED, message="zlib: *")
    if not obj.eof or len(data) > size:
        return replace(c, code=OWNED, message="zlib: *")
    if len(data) != size:
        return replace(c, code=OWNED, message=f"decompressed size {len(data)} does not match header's {size}")
    return replace(c, plain=data)


def padded(data, n, bad=False):
    z = zlib.compress(data)
    if len(z) > n:
        raise ValueError("not enough room for first member")
    return (flip(z) if bad else z) + bytes([0x9d]) * (n - len(z))


def samples():
    # Same inputs as BFD, independently classified. The direct maximum
    # blocks below also test the nonempty member without the leading
    # empty stream used to disable the BFD shortcut.
    for c in chain(bfd.retry_cases(), bfd.blocks()):
        yield candidate(c.name, c.size, c.wire)
    for c in bfd.blocks():
        yield candidate("direct-" + c.name, c.size, c.wire[len(zlib.compress(b"")):])
    for size in (4095, 4096, 4097, SHARD):
        for n in range((size + 7) // 8 - 1, (size + 7) // 8 + 2):
            for body in (size - 1, size, size + 1):
                for bad in (0, 1):
                    data = b"x" * body
                    yield candidate(f"pad-{size}-{n}-{body}-{bad}", size, padded(data, n, bad))
    data = Random(972).randbytes(4111)
    for size in [MAX - 1, MAX, MAX + 1, (1 << 64) - 1]:
        for wire in (b"", zlib.compress(data), flip(zlib.compress(data))):
            yield candidate(f"large-{size}-{len(wire)}-{sum(wire)}", size, wire)
    # High ratios force the bounded decoder to grow repeatedly.
    for size in (0, 19, 16383, 16384, 16385, SHARD, (4 << 20) + 13):
        data = b"x" * size
        z = zlib.compress(data, 9)
        for name, delta, wire in [
                ("exact", 0, z), ("under", -1, z), ("over", 1, z), ("adler", 0, flip(z)),
                ("truncated", 0, z[:-1]), ("early", 0, z[:len(z) // 2])]:
            if size + delta >= 0:
                yield candidate(f"grow-{size}-{name}", size + delta, wire)


class Observed(Case):
    def validate(self, header, output):
        super().validate(header, self.plain)
        if bool(output) != (self.size <= MAX):
            raise ValueError((self.name, "wrong size ceiling"))


def observation(c):
    return Observed(**vars(replace(c, op=OBSERVE, name=c.name + "-observe")))


def route(size, n, native, z):
    if size > MAX:
        return GATE
    if 4096 <= size <= 8 * n:
        if native == size:
            return NATIVE
        if z[0] == 2 and z[1] and z[2] == size:
            return FAST
    return MINIZ


def request(op, size, n, native, z):
    return QUERY.pack(op, size, n, native is not None, native or 0, *z)


def proposals():
    top = (1 << 64) - 1
    for size in (0, 1, 4095, 4096, 4097, SHARD - 1, SHARD, MAX - 1, MAX, MAX + 1, top):
        cut = (size + 7) // 8
        for n in sorted({0, max(0, cut - 1), cut, cut + 1, top // 8, top // 8 + 1, top}):
            for native in (None, size, max(0, size - 1), min(size + 1, top)):
                for code in range(7):
                    for used in (0, 1, n, top):
                        for made in (max(0, size - 1), size, min(top, size + 1)):
                            z = code, used, made
                            yield request(0, size, n, native, z), bytes([route(size, n, native, z)])


def checked(case, log, header, out):
    calls = list(bfd.decode(log))
    events = iter(calls)
    size, n = case.size, len(case.wire)

    def take(kind):
        item = next(events, None)
        if (item is None or item.kind != kind or item.available != n or
                (kind != bfd.MINIZ and len(item.out) != size)):
            raise ValueError((case.name, "wrong decoder", kind, n, size))
        return item

    native, z, data = None, bfd.SKIP, b""
    if 4096 <= size <= min(8 * n, MAX):
        first = take(bfd.NATIVE)
        if first.status == 0:
            bfd.check_success(case, 0, first)
            native = first.made
        if native == size:
            data = first.out
        else:
            second = take(bfd.FAST)
            z = second.status, second.used, second.made
            if z[0] == 2:
                bfd.check_success(case, 0, second)
                if z[1] and z[2] == size:
                    data = second.out
    path = route(size, n, native, z)
    snapshot = data
    message, status = "", 4
    if path == GATE:
        status = 255
        message = f"implausible decompressed size {size}"
    elif path == MINIZ:
        step = take(bfd.MINIZ)
        status, data = step.status, step.out
        if step.used or step.made != len(data) or len(data) > size:
            raise ValueError((case.name, "unbounded miniz result"))
        if status == 4:
            if len(data) != size:
                message = f"decompressed size {len(data)} does not match header's {size}"
        else:
            message = "zlib: " + MESSAGES[status]
            # Check the complete error vector, including any spare tail.
            length = min(size, 2 * n)
            while 0 < length < len(data):
                length = min(size, 2 * length)
            if length != len(data):
                raise ValueError((case.name, "miniz growth", len(data), size, n))
    if (next(events, None) is not None or header[HEADER.size:] != message.encode() or
            header[0] != (OWNED if message else 0) or out != (b"" if message else data)):
        raise ValueError((case.name, "different result", path, status, message, header[:90]))
    query = request(1, size, n, native, z) + case.wire + pack("<Q", len(snapshot)) + snapshot
    answer = pack("<BBQ", path, status, len(message)) + message.encode() + pack("<Q", len(data)) + data
    return query, answer, calls, path, status
