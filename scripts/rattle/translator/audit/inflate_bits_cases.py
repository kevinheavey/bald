"""Little-endian reference model for zlib-rs bit-buffer transitions."""
from collections import Counter
from hashlib import sha256
from random import Random
from struct import pack

(PRIME, NEED, PULL, REFILL, BITS, DROP, RETURN, ALIGN, CLEAR, SYNC, ADVANCE, UPDATE, READ,
 FAST, SLOW, CODES) = range(16)
MASK = (1 << 64) - 1


def needed(b, n):
    return max(0, n - b + 7) // 8


def codes(data, b, h, widths):
    # No register or speculative refill here. Index an arbitrary-precision
    # integer by the sum of the widths, then put back only its residual bits.
    bits = h + (int.from_bytes(data, "little") << b)
    consumed = 0
    values = bytearray()
    done = 0
    for width in widths:
        if len(data) - needed(b, consumed) < 15:
            break
        values.extend(pack("<Q", (bits >> consumed) % (1 << width)))
        consumed += width
        done += 1
    values.extend(b"\xcd" * (8 * (len(widths) - done)))
    read = needed(b, consumed)
    residual = b + 8 * read - consumed
    return values, done, read, residual, (bits >> consumed) % (1 << residual)


def run(data, start, first, widths, steps, stats):
    visible = data[start:start + first]
    p = b = h = 0
    output = bytearray()
    for op, arg, value in steps:
        answer = status = 0
        left = len(visible) - p
        if op == PRIME:
            h += (value % (1 << arg)) << b
            b += arg
        elif op in (NEED, PULL, FAST, SLOW):
            n = 1 if op == PULL else needed(b, arg)
            got = min(n, left)
            tail = int.from_bytes(visible[p:p + got], "little")
            h = (h | (tail << b)) & MASK
            b += got * 8
            p += got
            if got != n:
                status = 1
                stats["need_input"] += 1
            elif op == PULL:
                answer = tail
            elif op in (FAST, SLOW):
                answer = h % (1 << arg)
                b -= arg
                h >>= arg
        elif op == REFILL:
            h |= int.from_bytes(visible[p:p + 8], "little") << b
            h &= MASK
            p += (63 - b) // 8
            b = 56 + b % 8
        elif op == BITS:
            answer = h % (1 << arg)
        elif op in (DROP, ALIGN):
            n = arg if op == DROP else b % 8
            h >>= n
            b -= n
        elif op == RETURN:
            p -= b // 8
            b %= 8
            h %= 1 << b
        elif op == CLEAR:
            b = h = 0
        elif op == SYNC:
            answer = b // 8
            full = (h % (1 << b)) >> (b % 8)
            output.extend(pack("<I", full))
            h >>= b
            b = 0
        elif op == ADVANCE:
            p += min(arg, left)
        elif op == UPDATE:
            visible = data[arg:arg + value]
            p = 0
        elif op == READ:
            answer = min(left, arg)
            output.extend(visible[p:p + answer])
            output.extend(b"\xd7" * (arg - answer))
            p += answer
        elif op == CODES:
            values, answer, read, b, h = codes(visible[p:], b, h, widths)
            p += read
            output.extend(values)
            stats["codes"] += answer
            stats["short_loops"] += int(answer < len(widths))
        else:
            raise ValueError(op)
        remaining = len(visible) - p
        if p < 0 or remaining < 0 or h > MASK or b > 71 or b < 0:
            raise ValueError((op, p, remaining, b, h))
        output.extend(pack("<BQBQIII", status, answer, b, h, p, remaining, remaining + b // 8))
    return output


def samples():
    rng = Random(0x19510B17)

    def case(group, data, b, ops, start=0, end=None, widths=b""):
        seed = rng.getrandbits(64)
        normalized = [(PRIME, b, seed)]
        for step in ops:
            normalized.append((*step, *([0] * (3 - len(step)))))
        return group, data, start, (len(data) if end is None else end) - start, widths, normalized

    # Every alignment of the speculative word, including after the
    # arbitrary prefix. Compare both ways of returning the same code.
    for b in range(8):
        for n in range(57):
            for i in range(8):
                raw = rng.randbytes(i + 17)
                request = case("fast", raw, b, [(FAST, n)], i)
                yield request
                yield "slow", *request[1:5], [request[5][0], (SLOW, n, 0)]
            for available in range(needed(b, n)):
                yield case("short", rng.randbytes(available), b, [(SLOW, n)])

    # Include the high end of the 64-bit register. need_bits can return
    # with a bit count > 64. Record the implementation's exact truncation.
    for b in range(64):
        for n in range(65):
            for available in sorted({0, 8, max(0, needed(b, n) - 1)}):
                yield case("need", rng.randbytes(available), b, [(NEED, n), (BITS, min(n, 63)), (ALIGN,)])
        for available in (0, 1):
            yield case("pull", rng.randbytes(available), b, [(PULL,), (CLEAR,)])
        for n in range(1 + min(63, 64 - b)):
            yield case("prime", b"", b, [(PRIME, n, rng.getrandbits(64)), (BITS, n)])
        for n in range(57):
            yield case("lookahead", rng.randbytes(38), b,
                       [(ADVANCE, 8), (REFILL,), (BITS, n), (DROP, n), (REFILL,), (RETURN,)])
        if b < 40:
            yield case("sync", rng.randbytes(5), b, [(SYNC,), (READ, 8)])

    # A sync search can see a dirty high register after a refill. Bytes
    # above the logical end must never leak into the sync candidate array.
    for b in range(8):
        for remain in range(40):
            yield case("speculative_sync", b"\xff" * 18, b,
                       [(REFILL,), (DROP, 56 + b - remain), (SYNC,), (CLEAR,), (READ, 11)])

    # A partial caller buffer can be replaced without losing buffered bits.
    # Every split here is before, within or just after a read of a full word.
    for split in range(18):
        for b in range(8):
            for n in [0, 1, 7, 8, 9, 15, 16, 29, 32, 55, 56, 63, 64]:
                yield case("replace", rng.randbytes(35), b,
                           [(NEED, n), (UPDATE, split, 35 - split), (NEED, n), (BITS, min(63, n)),
                            (DROP, min(63, n)), (ALIGN,), (CLEAR,), (READ, 9), (ADVANCE, 0xffffffff)],
                           end=split)
    for size in range(42):
        for n in [0, 1, 7, 8, 9, 15, 16, 17, 31, 32, 33, 56]:
            yield case("copy", rng.randbytes(size), 0, [(READ, n), (READ, 41)])

    for b in range(8):
        for length in [15, 16, 17, 21, 22, 23, 30, 31, 32, 64, 128, 319, 1024, 4096]:
            for i, widths in enumerate([
                b"", bytes(11), bytes([1]) * 577, bytes([56]) * 123,
                bytes([15, 5, 15, 13, 10, 10, 7, 8, 9, 0]) * 56,
                bytes([8, 56, 0, 7, 56, 1, 15, 13]) * 83,
                bytes(rng.randrange(57) for _ in range(567)),
                bytes(rng.randrange(16) for _ in range(1890)),
            ]):
                raw = (bytes(length + i) if i == 2 else b"\xff" * (length + i) if i == 5
                       else rng.randbytes(length + i))
                yield case("codes", raw, b, [(CODES,), (SLOW, 56)], start=i, widths=widths)


def data(cases):
    stats = Counter()
    records = bytearray()
    expected = bytearray()
    alignments = set()
    pending = None
    for group, raw, start, first, widths, steps in cases:
        stats["cases"] += 1
        stats[group + "_cases"] += 1
        stats["steps"] += len(steps)
        records.extend(pack("<5I", len(raw), start, first, len(widths), len(steps)))
        if group == "fast":
            alignments.add((len(records) + start) % 8)
        records.extend(raw)
        records.extend(widths)
        for step in steps:
            records.extend(pack("<BIQ", *step))
        answer = run(raw, start, first, widths, steps, stats)
        if group == "fast":
            pending = answer
        if group == "slow" and pending != answer:
            raise ValueError("fast/slow inputs not paired")
        expected.extend(answer)
    stats["word_alignments"] = len(alignments)
    stats["size"] = len(expected)
    return bytes(records), bytes(expected), dict(stats, inputs=sha256(records).hexdigest(),
                                                 answers=sha256(expected).hexdigest())
