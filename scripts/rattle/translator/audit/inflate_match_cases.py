"""Put one chosen history match through DEFLATE and through the indexed match proof."""
from collections import Counter
from dataclasses import dataclass
from random import Random
from struct import pack, unpack_from
import zlib

LENGTHS = (3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67,
           83, 99, 115, 131, 163, 195, 227, 258)
DISTANCES = (1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769,
             1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577)
SUFFIX = bytes(range(32))
TOO_FAR = b"invalid distance too far back"
BAD_CHECK = b"incorrect data check"


def fixed(distance, length):
    """RFC 1951. Huffman codes run MSB first and extra bits LSB first."""
    if not (1 <= distance <= 32768 and 3 <= length <= 258):
        raise ValueError("not a DEFLATE match")
    bits = [1, 1, 0]  # BFINAL and fixed tables

    def emit(value, n, huffman=False):
        if not 0 <= value < 1 << n:
            raise ValueError((value, n))
        for i in (reversed(range(n)) if huffman else range(n)):
            bits.append((value >> i) & 1)

    index = max(i for i, base in enumerate(LENGTHS) if base <= length)
    d = max(i for i, base in enumerate(DISTANCES) if base <= distance)
    if index < 23:
        emit(index + 1, 7, True)
    else:
        emit(192 + index - 23, 8, True)
    emit(length - LENGTHS[index], 0 if length == 258 else max(0, index // 4 - 1))
    emit(d, 5, True)
    emit(distance - DISTANCES[d], max(0, d // 2 - 1))
    emit(0, 7, True)
    return sum(b << i for i, b in enumerate(bits)).to_bytes((len(bits) + 7) // 8, "little")


def stored(data):
    n = len(data)
    return pack("<BHH", 0, n, n ^ 65535) + data


@dataclass(frozen=True)
class Case:
    bits: int
    history: bytes
    seed: bytes
    distance: int
    length: int
    room: int
    corrupt: bool = False

    @property
    def size(self):
        return 1 << self.bits

    def expanded(self):
        # An independent logical history, without a physical wrap or chunk copies.
        source = self.history[-self.size:] + self.seed
        if self.distance > len(source):
            return None
        period = source[-self.distance:]
        return (period * (1 + self.length // len(period)))[:self.length]

    def wire(self):
        plain = self.history + self.seed + (self.expanded() or b"")
        cmf = ((self.bits - 8) << 4) | 8
        header = bytes([cmf, -(cmf << 8) % 31])
        blocks = b"".join(stored(self.history[i:i+self.size]) for i in range(0, len(self.history), self.size))
        if self.seed:
            blocks += stored(self.seed)
        return header + blocks + fixed(self.distance, self.length) + pack(">I", zlib.adler32(plain) ^ self.corrupt)

    def stream(self, room, wire):
        # Surplus input lets the speculative path read ahead past the EOB and trailer.
        payload = wire + SUFFIX
        return pack("<5I", self.bits, len(self.history), len(self.seed), room, len(payload)) + payload

    def indexed(self):
        n = len(self.history)
        head = n % self.size
        have = min(n, self.size)
        tail = self.history[-have:]
        window = tail[have-head:] + tail[:have-head] + bytes(self.size + 64 - have)
        return pack("<7I", self.size, head, have, len(self.seed), self.room,
                    self.distance, self.length) + window + self.seed

    def expected(self, room):
        expanded = self.expanded()
        if not room:
            kind, needed, output = 1, self.length, self.seed
        elif expanded is None:
            kind, needed, output = 2, 0, self.seed
        else:
            needed = max(0, self.length - room)
            kind, output = int(needed > 0), self.seed + expanded[:room]
        return pack("<BII", kind, needed, len(output)) + output


def samples():
    rng = Random(613022)

    def case(n, k, d, length, room, bits=9, corrupt=False):
        return Case(bits, rng.randbytes(n), rng.randbytes(k), d, length, room, corrupt)

    # Both sides of every output boundary, every legal length and all 260 slow capacities.
    for i in range(260):
        length = 3 + i % 256
        seed = i % 35
        for prior, distance, room in [(0, seed or 1, i), (512, seed + 1, length - 1),
                                      (517, seed + 6, length), (517, seed + length, length + 1)]:
            yield case(prior, seed, distance, length, room)
    # Just wrapped, recently wrapped, contiguous, in-output and too-far reads.
    for head in (0, 1, 2, 15, 16, 31, 32, 33, 63, 127, 255, 257, 511):
        for seed in (0, 1, 32, 257):
            for back in (-31, -1, 0, 1, 2, head - 1, head, head + 1, head + 31, 511, 512):
                d = seed + back
                if 1 <= d <= 512:
                    for n in (head, 512 + head):
                        yield case(n, seed, d, 258, rng.choice([0, 1, 15, 31, 32, 257, 258, 259]))
    # Low and high ends of every distance code, including the 32 KiB limit.
    for d in sorted(set(DISTANCES) | {x - 1 for x in DISTANCES[1:]} | {32768}):
        for n, seed, length, room in ((d, 0, 258, 1), (d - 1, 0, 3, 0), (d - 1, 1, 32, 33),
                                      (32768 + d // 2, 0, 258, 257)):
            yield case(n, seed, d, length, room, 15)
    # Keep the match valid but reject the Adler trailer, including after a resume.
    for bits in range(9, 16):
        for room in (0, 1, 31, 32, 257, 258, 259):
            yield case((1 << bits) + 7, 13, 31, 258, room, bits, True)
    for _ in range(1024):
        yield case(rng.randrange(1024), rng.randrange(259), rng.randint(1, 512),
                   rng.randint(3, 258), rng.randrange(260))


def data(cases):
    indexed, expected, streams = bytearray(), bytearray(), bytearray()
    counts = Counter()
    for i, case in enumerate(cases):
        wire = case.wire()
        expansion = case.expanded()
        check = zlib.decompressobj()
        try:
            plain = check.decompress(wire + SUFFIX) + check.flush()
        except zlib.error as e:
            reason = TOO_FAR if expansion is None else BAD_CHECK
            if (expansion is not None and not case.corrupt) or reason.decode() not in str(e):
                raise ValueError(("unexpected zlib rejection", i)) from e
        else:
            if (case.corrupt or expansion is None or not check.eof or check.unused_data != SUFFIX
                    or check.unconsumed_tail or plain != case.history + case.seed + expansion):
                raise ValueError(("unexpected zlib acceptance", i))
        indexed.extend(case.indexed())
        for room in (260, case.room):
            streams.extend(case.stream(room, wire))
            expected.extend(case.expected(room))
        counts["cases"] += 1
        counts["too_far"] += expansion is None
        counts["bad_check"] += case.corrupt
        counts["overlap"] += expansion is not None and case.length > case.distance
        counts["no_room"] += case.room == 0
        counts["no_room_too_far"] += case.room == 0 and expansion is None
        counts["partial"] += expansion is not None and 0 < case.room < case.length
        back = case.distance - len(case.seed)
        head = len(case.history) % case.size
        if expansion is not None and back > 0:
            counts["history"] += 1
            counts["window_then_output"] += back < case.length
            counts["wrapped_copy"] += 0 < head < back and back - head < case.length
    return bytes(indexed), bytes(expected), bytes(streams), counts


def consumed(case, size):
    # At the end of the distance the only unread bits of the member are
    # the 7-bit EOB, alignment and 4-byte trailer. If the code ended one
    # bit into a byte, all seven EOB bits are already in the reservoir.
    length, distance = case.length, case.distance
    symbol = max(i for i, base in enumerate(LENGTHS) if base <= length)
    width = 7 if symbol < 23 else 8
    extra = 0 if length == 258 else max(0, (length - 3).bit_length() - 3)
    back = max(0, (distance - 1).bit_length() - 2)
    bits = 3 + width + extra + 5 + back
    return size - 4 - (bits % 8 != 1)


def validate(cases, response):
    pos = 0
    counts = Counter()

    def step(cap, status, consumed, produced, message, data):
        nonlocal pos
        code, used, total, n = unpack_from("<BQQB", response, pos)
        pos += 18
        text = response[pos:pos+n]
        pos += n
        actual = (code, used, total, text)
        if actual != (status, consumed, produced, message):
            raise ValueError(("step", i, room, actual, (status, consumed, produced, message)))
        if len(data) > cap or response[pos:pos+len(data)] != data:
            raise ValueError(("output", i, room, cap))
        pos += cap
        counts[("ok", "short", "end", "error")[code]] += 1

    for i, c in enumerate(cases):
        wire = len(c.wire())
        prior = len(c.history)
        full = prior + len(c.seed)
        match = c.expanded()
        for room in (260, c.room):
            for j, start in enumerate(range(0, prior, c.size), 1):
                data = c.history[start:start+c.size]
                end = start + len(data)
                step(len(data), 0, 2 + j * 5 + end, end, b"", data)
            first = c.seed
            cap = len(first) + room
            if not room or (match is not None and room < len(match)):
                step(cap, 1, consumed(c, wire), full + room, b"", first + (match or b"")[:room])
                first = b""
                cap = 260
                if match is not None and c.distance > c.size:
                    # A valid distance may reach into the same output
                    # beyond the window. A suspended match has to find
                    # that distance in the saved window on the next call.
                    step(cap, 3, consumed(c, wire), full + room, TOO_FAR, b"")
                    counts["lost_history"] += 1
                    continue
                if match is not None:
                    first = match[room:]
            elif match is not None:
                first += match
            if match is None:
                step(cap, 3, consumed(c, wire), full, TOO_FAR, first)
            else:
                step(cap, 3 if c.corrupt else 2, wire, full + len(match), BAD_CHECK if c.corrupt else b"", first)
    if pos != len(response):
        raise ValueError(("wrong response length", pos, len(response)))
    return counts
