"""Independent DEFLATE cases and wire-format checks for compression.py."""
from dataclasses import dataclass
from random import Random
from struct import pack, unpack_from
import zlib


@dataclass(frozen=True)
class Case:
    operation: int
    argument: int
    data: bytes
    expected: bytes | None

    def request(self):
        return pack("<BII", self.operation, self.argument, len(self.data)) + self.data


def exact(data, wbits):
    d = zlib.decompressobj(wbits)
    plain = d.decompress(data) + d.flush()
    if not d.eof or d.unused_data or d.unconsumed_tail:
        raise ValueError("incomplete or trailing compressed bytes")
    return plain


def match_three(distance):
    """Emit one fixed-Huffman block with an exact three-byte copy."""
    bits = []

    def code(value, n):
        bits.extend((value >> i) & 1 for i in reversed(range(n)))

    seed = b"ABCD"[:distance]
    if distance != len(seed) or distance == 0:
        raise ValueError("only distances without extra bits")
    bits.extend([1, 1, 0])  # last, fixed
    for b in seed:
        code(48 + b, 8)
    code(1, 7)  # 257, length 3
    code(distance - 1, 5)
    code(0, 7)  # end of block
    stream = sum(b << i for i, b in enumerate(bits)).to_bytes((len(bits) + 7) // 8, "little")
    plain = seed + (seed * 3)[:3]
    if exact(stream, -15) != plain:
        raise ValueError("incorrect fixed block")
    return stream, plain


def inputs():
    rng = Random(0x225AFF)
    yield b""
    yield b"x"
    yield b"aba"
    yield bytes(range(256))
    for n in (257, 258, 259, 4096, 32767, 32768, 32769, 65535, 65536, 65537, 262144):
        yield (b"reloc\x00.text\x00" * (n // 12 + 1))[:n]
    for n in (77, 511, 4097, 32768, 65537):
        yield rng.randbytes(n)
    for n in (200, 32771, 70033):
        yield bytes(rng.randrange(13) for _ in range(n))


def cases():
    for distance in range(1, 5):
        stream, plain = match_three(distance)
        for op in (0, 2):
            yield Case(op, len(plain), stream, plain)
    for i, data in enumerate(inputs()):
        for level in (0, 1, 6, 9):
            for op in (4, 5):
                yield Case(op, level, data, data)
        for level in (0, 1, 9):
            z = zlib.compress(data, level)
            raw = z[2:-4]
            if exact(raw, -15) != data:
                raise ValueError("wrong raw stream")
            for op, stream in [(0, raw), (1, z)]:
                yield Case(op, max(len(data), 1), stream, data)
                yield Case(op, len(data) + 4096, stream, data)
                if data:
                    yield Case(op, len(data) - 1, stream, None)
            yield Case(1, len(data) + 8, z[:-1] + bytes([z[-1] ^ 1]), None)
            yield Case(1, len(data) + 8, z[:-1], None)
            # The block walker expects an exact prefix and exact output.
            yield Case(2, len(data), raw, data)
            yield Case(2, len(data) + 1, raw, None)
            yield Case(2, len(data), raw + b"x", None)
            yield Case(3, len(data), raw, None)
        if i % 3 == 2:
            stream = zlib.compressobj(6, wbits=-15)
            first = stream.compress(data) + stream.flush(zlib.Z_FULL_FLUSH)
            second = stream.compress(data) + stream.flush()
            if exact(first + second, -15) != data * 2 or exact(second, -15) != data:
                raise ValueError("split should be independent")
            yield Case(3, len(data), first, data)
            yield Case(2, len(data), second, data)
            yield Case(2, len(data), first, None)
            yield Case(2, len(data) * 2, first + second, data * 2)
    # Exact, short and long independent shards. Keep the compressed bytes
    # and output limits independent, even when a piece happened to compress.
    for n in (262143, 262144, 262145):
        first_data = Random(n).randbytes(n)
        last_data = (b"shard" * ((n + 4) // 5))[:n]
        s = zlib.compressobj(1, wbits=-15)
        first = s.compress(first_data) + s.flush(zlib.Z_FULL_FLUSH)
        last = s.compress(last_data) + s.flush()
        if exact(first + last, -15) != first_data + last_data or exact(last, -15) != last_data:
            raise ValueError("bad independent pieces")
        for op, encoded, plain in [(3, first, first_data), (2, last, last_data)]:
            yield Case(op, n, encoded, plain)
            yield Case(op, n - 1, encoded, None)
            yield Case(op, n + 1, encoded, None)
            yield Case(op, n, encoded[:-1], None)
    # A sync flush can look like a valid cut but retain the dictionary.
    data = Random(991).randbytes(8000)
    stream = zlib.compressobj(6, wbits=-15)
    first = stream.compress(data) + stream.flush(zlib.Z_SYNC_FLUSH)
    second = stream.compress(data) + stream.flush()
    try:
        exact(second, -15)
    except zlib.error:
        pass
    else:
        raise ValueError("test needs a reference to earlier output")
    if exact(first + second, -15) != data * 2:
        raise ValueError("invalid dictionary control")
    yield Case(3, len(data), first, data)
    yield Case(2, len(data), second, None)
    yield Case(2, len(data) * 2, first + second, data * 2)
    for value in (b"", b"\x07", b"\x01\x14", b"\x01\x01\x00\x01\x00a", b"\xff" * 13):
        for op in (0, 1, 2, 3):
            yield Case(op, 32, value, None)


def validate(samples, answers):
    offset = 0
    ends = []
    for i, case in enumerate(samples):
        status, size = unpack_from("<BI", answers, offset)
        offset += 5
        result = answers[offset:offset + size]
        offset += size
        label = (i, case.operation, case.argument, len(case.data), status, size)
        if len(result) != size or (case.expected is None) != (status != 0):
            raise ValueError(("invalid status or size", label))
        if case.operation < 2 and size > case.argument:
            raise ValueError(("exceeded output limit", label))
        if case.operation in (2, 3) and size != case.argument:
            raise ValueError(("short block buffer", label))
        if case.expected is not None:
            plain = exact(result, -15 if case.operation == 4 else 15) if case.operation >= 4 else result
            if plain != case.expected:
                raise ValueError(("payload mismatch", label))
            if case.operation in (2, 3):
                if answers[offset:offset + 4] != pack("<I", zlib.adler32(plain)):
                    raise ValueError(("piece checksum mismatch", label))
                offset += 4
        ends.append(offset)
    if offset != len(answers):
        raise ValueError("trailing output")
    return ends
