"""Wire-level literals, including treeless reuse across intervening blocks."""
from collections import Counter
from dataclasses import dataclass
from struct import pack

from codec_verdict import compare
from ruzstd_cases import SHARD
from ruzstd_fse_cases import field
from ruzstd_huffman_cases import raw
from ruzstd_literals_cases import packed, streams
from ruzstd_steps import Oracle, STATE, complete_requests
from ruzstd_weights import block
from zstd_sinks import Independent

TREE = raw([1, 2])


def encode(data):
    """The direct tree assigns 00 to zero, 1 to one and 01 to two."""
    bits = "1" + "".join(("00", "1", "01")[s] for s in data)
    return int(bits, 2).to_bytes((len(bits) + 7) // 8, "little")


def parts(data, form):
    if not form:
        return [encode(data)]
    size = (len(data) + 3) // 4
    return [encode(data[i * size:(i + 1) * size]) for i in range(4)]


@dataclass(frozen=True)
class Chunk:
    body: bytes
    decoded: bytes
    kind: int = 2

    def wire(self, last):
        size = len(self.decoded) if self.kind == 1 else len(self.body)
        return block(size << 3 | self.kind << 1 | int(last)) + self.body


def coded(data, form=0, *, reuse=False, payload=None):
    src = (b"" if reuse else TREE) + (streams(parts(data, form)) if payload is None else payload)
    return Chunk(packed(3 if reuse else 2, len(data), len(src), form=form) + src + b"\0", data)


def intermediates():
    raw_bytes = b"\x00intervening-raw" * 4
    repeated = b"Q" * 79
    yield Chunk(raw_bytes, raw_bytes, 0)
    yield Chunk(repeated[:1], repeated, 1)
    yield Chunk(packed(0, len(raw_bytes)) + raw_bytes + b"\0", raw_bytes)
    yield Chunk(packed(1, len(repeated)) + repeated[:1] + b"\0", repeated)


def wire(oracle, chunks):
    plain = b"".join(b.decoded for b in chunks)
    frames = [b.wire(i + 1 == len(chunks)) for i, b in enumerate(chunks)]
    return SHARD + b"".join(frames) + pack("<I", oracle.checksum(plain, len(plain))), plain


@dataclass(frozen=True)
class Trial:
    name: str
    chunks: tuple[Chunk, ...]
    error: str = ""
    different: bool = False


def sessions():
    data = bytes([0, 2, 1, 2, 1, 0, 1]) * 32
    first = coded(data)

    def reject(name, chunk, error, preceding=()):
        return Trial(name, (*preceding, chunk), f"DecompressLiteralsError({error})")

    yield Trial("one", (first,))
    yield reject("no_table", coded(data, reuse=True), "UninitializedHuffmanTable")
    for form in range(1, 4):
        for n in range(4):
            second = coded(data[::-1][n:], form, reuse=True)
            yield Trial("four", (coded(data[n:], form),))
            yield Trial("reuse", (first, second))
            yield Trial("intervening", (first, *intermediates(), second))

    # A one-bit zero can be decoded as 00 by reading one extra zero.
    # For four streams ruzstd checks each cursor but only the combined
    # output length. libzstd rejects both the extra bit and the uneven split.
    yield Trial("one_extra", (coded(b"\0", payload=b"\x02"),), different=True)
    uneven = streams([encode(data), b"\1", b"\1", b"\1"])
    yield Trial("unbalanced", (coded(data, 1, payload=uneven),), different=True)
    yield reject("one_count", coded(b"\0" * 2, payload=b"\x02"),
                 "DecodedLiteralCountMismatch { decoded: 1, expected: 2 }")
    padding = "ExtraPadding { skipped_bits: 9 }"
    overread = "BitstreamReadMismatch { read_til: -3, expected: -2 }"
    yield reject("one_padding", coded(data, payload=b"\0"), padding)
    for n in range(6):
        yield reject("short_jump", coded(data, 1, payload=b"\0" * n),
                     f"MissingBytesForJumpHeader {{ got: {n} }}")
    yield reject("beyond", coded(data, 2, payload=b"\xff" * 7),
                 "MissingBytesForLiterals { got: 1, needed: 196605 }")
    for i in range(4):
        for name, replacement, error in [
            ("absent", b"", padding), ("padding", b"\0", padding), ("overread", b"\x02", overread)
        ]:
            xs = parts(data, 1)
            xs[i] = replacement
            yield reject(name + str(i), coded(data, 1, payload=streams(xs)), error)

    yield Trial("short_header", (Chunk(b"\x0e\x01", data),),
                "LiteralsSectionParseError(NotEnoughBytes { have: 2, need: 5 })")
    yield Trial("short_source", (Chunk(packed(2, 200, 50) + TREE, data),),
                "MalformedSectionHeader { expected_len: 50, remaining_bytes: 2 }")
    yield Trial("short_sequence", (Chunk(first.body[:-1], data),),
                "SequencesHeaderParseError(NotEnoughBytes { need_at_least: 1, got: 0 })")
    yield Trial("trailing", (Chunk(first.body + b"\xff", data),),
                "DecodeSequenceError(ExtraBits { bits_remaining: 8 })")
    yield reject("reuse_padding", coded(data, reuse=True, payload=b"\0"), padding, (first,))
    yield Trial("reuse_short_source", (first, *intermediates(), Chunk(packed(3, 64, 8) + b"\0", data)),
                "MalformedSectionHeader { expected_len: 8, remaining_bytes: 1 }")


def answer(case, first, wire_bytes, plain, validate, corrupt, empty):
    if case.error:
        # The failing block's header was read. The decoder still owns
        # any earlier blocks in this small frame, with nothing collectable.
        completed = case.chunks[:-1]
        consumed = len(SHARD) + sum(len(x.wire(False)) for x in completed) + 3
        message = f"Failed to parse block header: {case.error}"
        result = b"\1" + field(message.encode()) + pack(STATE, 0, consumed, len(completed), 0, 0, 0, 0, 1, empty)
        written = first + b"\xa7" * len(plain)
    else:
        checksum = int.from_bytes(wire_bytes[-4:], "little")
        stored = checksum ^ (int(corrupt) << 24)
        written = first + plain
        result = b"\0" + field(pack("<Q", len(written))) + pack(
            STATE, 1, len(wire_bytes), len(case.chunks), 0, 0, 1, stored, 1, checksum)
    if validate:
        result = bytes([not case.error and not corrupt])
    return result + b"\xa7" + written + b"\xa7"


def exercise(programs):
    oracle, independent = Oracle(), Independent()
    prior = wire(oracle, (coded(bytes([1, 2, 0]) * 71),))
    empty = oracle.checksum(b"", 0)
    items, expected, stats = [], bytearray(), Counter()
    for case in sessions():
        second, decoded = wire(oracle, case.chunks)
        for prefix, first in [(b"", b""), prior]:
            for corrupt in (False, True):
                src = prefix + second[:-1] + bytes([second[-1] ^ int(corrupt)])
                size = len(first) + len(decoded)
                native = None if case.error or case.different or corrupt else first + decoded
                if independent.decode(src, size) != native:
                    raise ValueError((case.name, len(case.chunks), size, "native literal acceptance"))
                for validate in (False, True):
                    items.append((case.name, 7 if validate else 8, size, src, None))
                    stats[case.name] += 1
                    expected += answer(case, first, second, decoded, validate, corrupt, empty)

    def check(out):
        if out != expected:
            i = next((i for i, (x, y) in enumerate(zip(out, expected)) if x != y), min(len(out), len(expected)))
            raise ValueError(("different literal frame result", i, out[i:i + 32], expected[i:i + 32]))
        return stats

    compare(programs, "literal_frames", complete_requests(items), check, len(items))


def reader_inputs():
    """Cross the bulk, streaming, and direct fallback thresholds."""
    oracle = Oracle()
    for case in sessions():
        if case.name not in ("one_extra", "unbalanced", "one_padding"):
            continue
        for size in (4096, 128 << 10, 4 << 20):
            chunks = list(case.chunks)
            remaining = size - len(chunks[0].decoded)
            stored = {4096: remaining, 4 << 20: 512 << 10}.get(size, 0)
            while remaining:
                n = min(remaining, 128 << 10)
                piece = bytes([len(chunks)]) * n
                if stored:
                    chunks.append(Chunk(piece, piece, 0))
                    stored -= n
                else:
                    chunks.append(Chunk(piece[:1], piece, 1))
                remaining -= n
            encoded, plain = wire(oracle, chunks)
            yield f"literal-{size}-{case.name}", size, encoded, None if case.error else plain
