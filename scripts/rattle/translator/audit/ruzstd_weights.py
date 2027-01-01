"""Interleaved FSE endings on either side of the Huffman weight limit."""
from collections import Counter
from dataclasses import dataclass
from struct import pack

from codec_verdict import compare
from ruzstd_cases import SHARD
from ruzstd_fse_cases import encode, field, spread
from ruzstd_steps import Oracle, STATE, complete_requests
from zstd_sinks import Independent


def description(total):
    """Supply total-2 successful one-bit updates, then one padded update.

    Both states start at 31 and repeatedly decode weight one. For 257
    weights the first state emits a zero before joining state 31. This
    leaves 256 ones, so the missing weight still fills a power of two.
    """
    if total not in range(252, 260):
        raise ValueError(total)
    probs = [16, 16]
    header, at = encode(5, probs)
    rows = list(spread(5, probs))
    if (at, rows[29], rows[31]) != (14, (0, 1, 30), (1, 1, 30)):
        raise ValueError("review binary FSE rows")
    # Read from the high end, starting just after the stop bit.
    bits = 10 + total - 2
    stream = (1 << (bits + 1)) - 1
    if total == 257:
        stream ^= (31 ^ 29) << (bits - 5)
    payload = header[:2] + stream.to_bytes(bits // 8 + 1, "little")
    return bytes([len(payload)]) + payload


def block(header):
    return header.to_bytes(3, "little")


@dataclass(frozen=True)
class Boundary:
    total: int
    size: int
    wire: bytes
    plain: bytes | None
    blocks: int
    checksum: int

    @property
    def accepted_native(self):
        return self.total in (252, 254, 255)

    @property
    def error(self):
        if self.total == 253:
            return "LeftoverIsNotAPowerOf2 { got: 3 }"
        if self.total >= 258:
            return "TooManyWeights { got: 256 }"
        return ""


def frame(oracle, total, size=96):
    if size not in (96, 4096, 128 << 10, 4 << 20):
        raise ValueError(size)
    # The last symbol occupies the highest canonical code. Use it
    # throughout one compressed literal stream, with zero sequences.
    # 253, 258 and 259 fail before reaching that stream.
    width = {252: 6, 254: 7, 255: 8}.get(total, 1)
    bits = 96 * width + 1
    literals = description(total) + ((1 << bits) - 1).to_bytes((bits + 7) // 8, "little")
    body = block(2 | 96 << 4 | len(literals) << 14) + literals + b"\0"
    wire = bytearray(SHARD + block(len(body) << 3 | 4 | int(size == 96)) + body)
    # ruzstd stores the symbol number in a u8. Its two final exits can
    # reach a count above 255 before the next pair's limit check.
    plain = bytearray([total % 256] * 96)
    blocks = 1
    # Enter the native bulk, native stream and direct fallback paths by
    # changing only the amount and representation of trailing plaintext.
    store = {4096: 4000, 4 << 20: 512 << 10}.get(size, 0)
    while len(plain) < size:
        n = min(size - len(plain), 128 << 10)
        last = int(len(plain) + n == size)
        piece = bytes([blocks]) * n
        if store:
            wire += block(n << 3 | last) + piece
            store -= n
        else:
            wire += block(n << 3 | 2 | last) + piece[:1]
        plain += piece
        blocks += 1
    checksum = oracle.checksum(bytes(plain), size)
    wire += pack("<I", checksum)
    decoded = None if total in (253, 258, 259) else bytes(plain)
    return Boundary(total, size, bytes(wire), decoded, blocks, checksum)


def reader_inputs():
    oracle = Oracle()
    for size in (4096, 128 << 10, 4 << 20):
        for total in (255, 256, 257, 258):
            yield frame(oracle, total, size)


def answer(case, validator, corrupt, empty):
    if case.plain is None:
        written = bytes([0xa7]) * case.size
        message = f"Failed to parse block header: DecompressLiteralsError(HuffmanTableError({case.error}))"
        result = b"\1" + field(message.encode()) + pack(STATE, 0, 9, 0, 0, 0, 0, 0, 1, empty)
    else:
        written = case.plain
        stored = case.checksum ^ (int(corrupt) << 24)
        result = b"\0" + field(pack("<Q", len(written))) + pack(
            STATE, 1, len(case.wire), case.blocks, 0, 0, 1, stored, 1, case.checksum)
    if validator:
        result = bytes([case.plain is not None and not corrupt])
    return result + b"\xa7" + written + b"\xa7"


def exercise(programs):
    oracle = Oracle()
    independent = Independent()
    items, expected, stats = [], bytearray(), Counter()
    empty = oracle.checksum(b"", 0)
    for size in (96, 4096, 128 << 10):
        for n in range(252, 260):
            case = frame(oracle, n, size)
            for corrupt in (False, True):
                wire = case.wire
                if corrupt:
                    wire = wire[:-1] + bytes([wire[-1] ^ 1])
                native = case.plain if case.accepted_native and not corrupt else None
                if independent.decode(wire, size) != native:
                    raise ValueError(("review native weight limit", size, n, corrupt))
                for validator in (False, True):
                    items.append((str(n), 7 if validator else 8, size, wire, case.plain))
                    expected += answer(case, validator, corrupt, empty)
                    stats[str(n)] += 1

    def check(out):
        if out != expected:
            i = next((i for i, (x, y) in enumerate(zip(out, expected)) if x != y), min(len(out), len(expected)))
            raise ValueError(("different Huffman limit result", i, out[i:i + 32], expected[i:i + 32]))
        return stats

    compare(programs, "weight_limit", complete_requests(items), check, len(items))
