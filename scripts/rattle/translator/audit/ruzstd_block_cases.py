"""Cross-check block sizes, consumed input, entropy state and exact ring writes."""
from collections import Counter
from dataclasses import dataclass
from random import Random
from struct import pack, unpack_from

import ruzstd_execution_cases as execute
from ruzstd_fse_cases import field, number
import ruzstd_huffman_cases as huffman
import ruzstd_literal_frames as frames
import ruzstd_literals_cases as literals
import ruzstd_sequences_cases as sequences

LIMIT = 1 << 17
EOF = 'Error { kind: UnexpectedEof, message: "failed to fill whole buffer" }'


def header(kind, size, last=True):
    return frames.block((size << 3) | (kind << 1) | int(last))


def compressed(body, *, last=True):
    return header(2, len(body), last) + body


@dataclass(frozen=True)
class Trial:
    name: str
    chunks: tuple
    cap: int = 512
    head: int = 505

    def request(self):
        return pack("<III", self.cap, self.head, len(self.chunks)) + b"".join(field(x) for x in self.chunks)


class Decoder:
    def __init__(self, case, stats):
        seed = execute.Session(case.name, b"\xa5" * case.cap, case.head, 0, case.chunks, window=LIMIT)
        self.ring = execute.History(seed, stats)
        self.huf = huffman.Table()
        self.fse = sequences.Session()
        self.fse.sequences.clear()
        self.loaded = b""
        self.literals = bytearray()
        self.header = bytes(3)
        self.state = 0
        self.stats = stats

    def process(self):
        h = literals.Header()
        n, error = h.parse(self.loaded, self.stats)
        if error:
            return f"LiteralsSectionParseError({error})"
        rest = self.loaded[n:]
        need = (h.size if h.kind == 0 else 1) if h.kind < 2 else h.encoded
        if len(rest) < need:
            return f"MalformedSectionHeader {{ expected_len: {need}, remaining_bytes: {len(rest)} }}"
        self.literals.clear()
        consumed, error = h.decode(self.huf, rest[:need], self.literals, self.stats)
        if error:
            return f"DecompressLiteralsError({error})"
        if consumed != need:
            raise ValueError("literal section did not consume its payload")
        rest = rest[need:]
        # The little header is fresh per call. The tables and output
        # vector persist, including on failures before sequences.clear().
        self.fse.modes = None
        self.fse.count = 0
        n, error = self.fse.parse(rest)
        if error:
            return f"SequencesHeaderParseError({error})"
        payload = rest[n:]
        if self.fse.count:
            error = self.fse.decode(payload, self.stats)
            if error:
                return f"DecodeSequenceError({error})"
            _, error = self.ring.block(self.literals, self.fse.sequences)
            return f"ExecuteSequencesError({error})" if error else ""
        if payload:
            return f"DecodeSequenceError(ExtraBits {{ bits_remaining: {8 * len(payload)} }})"
        self.ring.literals(self.literals)
        self.fse.sequences.clear()
        return ""

    def push(self, chunk):
        if len(self.ring.live) + len(chunk) >= self.ring.cap:
            raise ValueError("fixture would grow the ring")
        old = self.ring.counter
        self.ring.literals(chunk)
        # Raw and RLE go straight to the ring. Only push and repeat
        # update total_output_counter in the selected implementation.
        self.ring.counter = old

    def raw(self, body, n):
        # A raw block can require two read_exact calls. Each zeroes its
        # destination before reading. Neither advances tail on failure.
        r = self.ring
        if len(r.live) + n >= r.cap:
            raise ValueError("raw block would grow the ring")
        if len(body) >= n:
            self.push(body[:n])
            return ""
        pos = r.tail()
        a = min(r.cap - pos, n)
        if len(body) < a:
            r.data[pos:pos + a] = bytes(a)
        else:
            r.data[pos:pos + a] = body[:a]
            r.data[:n-a] = bytes(n-a)
        return "ReadError { step: Raw, source: EOF }"

    def read(self, chunk):
        if len(chunk) < 3:
            return number(len(chunk)) + b"\0", 0, b"", "ReadError(EOF)"
        self.header = chunk[:3]
        first = number(3)
        word = int.from_bytes(self.header, "little")
        kind, last, n = word >> 1 & 3, word & 1, word >> 3
        if kind == 3:
            return first + b"\0", 0, chunk[3:], "FoundReservedBlock"
        if n > LIMIT:
            return first + b"\0", 0, chunk[3:], f"BlockSizeError(BlockSizeTooLarge {{ size: {n} }})"
        self.header = bytes(3)
        self.state = 1
        size, expanded = (1 if kind == 1 else n), (0 if kind == 2 else n)
        first += pack("<BBBII", 3, last, kind, size, expanded)
        body, rest = chunk[3:3+size], chunk[3+size:]
        self.stats[("raw_blocks", "rle_blocks", "compressed_blocks")[kind]] += 1
        if kind == 0:
            error = self.raw(body, n)
        elif kind == 1:
            error = "" if body else "ReadError { step: RLE, source: EOF }"
            if body:
                self.push(body * n)
        else:
            if len(body) == size:
                self.loaded = body
                error = self.process()
            else:
                self.loaded = self.loaded[:size].ljust(size, b"\0")
                error = "BlockContentReadError(EOF)"
            if error:
                error = f"DecompressBlockError({error})"
        if not error:
            self.state = 0
        return first, 0 if error else size, rest, error

    def snapshot(self):
        r, f = self.ring, self.fse
        return (self.header + bytes([self.state]) + field(self.loaded) + field(self.literals)
                + self.huf.snapshot() + b"".join(t.snapshot() for t in f.tables)
                + number(len(f.sequences)) + b"".join(pack("<III", *s) for s in f.sequences)
                + pack("<IIIQIIQ", *r.offsets, r.counter, r.tail(), len(r.live), execute.EMPTY_HASH) + r.data)


def validate(cases, out):
    pos = 0
    stats = Counter()

    def check(label, expected):
        nonlocal pos
        found = out[pos:pos + len(expected)]
        if found != expected:
            at = next((j for j, (x, y) in enumerate(zip(expected, found)) if x != y), len(found))
            raise ValueError((trial.name, i, label, at, pos + at, expected[at:at + 48], found[at:at + 48]))
        pos += len(expected)

    for trial in cases:
        stats["sessions"] += 1
        decoder = Decoder(trial, stats)
        for i, chunk in enumerate(trial.chunks):
            stats["requests"] += 1
            first, size, left, error = decoder.read(chunk)
            check("header", first)
            check("body", number(size) + field(left))
            check("variant", field(error.replace("EOF", EOF).encode()))
            length, = unpack_from("<I", out, pos)
            if len(out) - pos - 4 < length or bool(length) != bool(error):
                raise ValueError((trial.name, i, "missing diagnostic"))
            # Error display is compared verbatim across all executables.
            out[pos + 4:pos + 4 + length].decode()
            pos += 4 + length
            check("workspace", decoder.snapshot())
            if error:
                stats["errors"] += 1
            else:
                stats["accepted"] += 1
    if pos != len(out):
        raise ValueError("unexpected block responses")
    return dict(stats)


def probes():
    for kind in range(4):
        for size in (0, 1, 2, 31, 32, 255, 256, 8191, 8192, LIMIT - 1, LIMIT, LIMIT + 1, (1 << 21) - 1):
            for last in (False, True):
                count = min(size, LIMIT)
                source = bytes(range(256)) * ((count + 255) // 256)
                body = b"!" if kind == 1 else source[:count]
                cap = max(count + 67, 101)
                yield Trial(f"tag{kind}-{size}-{last}", (header(kind, size, last) + body + b"trailing",), cap, cap - 3)

    lead = compressed(literals.packed(0, 3) + b"abc\0", last=False)
    for kind in range(3):
        body = header(kind, 11, False) + bytes(range(1 if kind == 1 else 11))
        for cut in range(len(body)):
            yield Trial(f"short{kind}-{cut}", (lead, body[:cut], lead))

    for t in frames.sessions():
        yield Trial(t.name, tuple(chunk.wire(i == len(t.chunks) - 1) for i, chunk in enumerate(t.chunks)),
                    4096, 4053)


def record(data, *, literal=b""):
    return compressed(literals.packed(0, len(literal)) + literal + data.header + data.source)


def examples():
    start = sequences.repeat(1, (1, 2, 0))
    first = record(start, literal=b"Z")
    again = record(sequences.Case(sequences.header(1, 0xfc), start.source[3:]), literal=b"Q")
    yield Trial("replicate", (first, again, compressed(b"\0\0")))
    # Empty match history, first repeat with zero literals and OF = 3.
    yield Trial("zero", (record(sequences.repeat(1, (0, 1, 0), high=True)),))
    yield Trial("dictionary", (record(sequences.repeat(1, (0, 0, 0))),))
    yield Trial("cut_literals", (record(sequences.repeat(2, (1, 2, 0)), literal=b"x"),))
    yield Trial("extra_after_zero", (first, compressed(b"\0\0\x17"), again))
    yield Trial("long_empty", (first, compressed(b"\0\x80\0"), again))
    yield Trial("empty_first", (again, first, again))
    yield Trial("jumbo", (record(sequences.repeat(32768, (0, 2, 0))),), LIMIT, LIMIT - 17)


def counts():
    # Force all number-of-sequences encodings through a successful
    # history copy. The last block expands to exactly 128 KiB.
    for n in (127, 128, 32511, 32512, 43690):
        records = sequences.repeat(n, (0, 2, 0))
        seed = header(0, 1, False) + b"Z"
        end = b"xy" if n == 43690 else b""
        yield Trial(f"count{n}", (seed, record(records, literal=end)), 3 * n + 21, 3 * n - 3)


def cases():
    yield from transfers()
    yield from counts()
    yield from probes()
    yield from examples()
    rng = Random(12345)
    first = record(sequences.repeat(2, (1, 2, 0)), literal=b"xy")
    faults = [
        b"", b"\x04", b"\x0c\0", b"\x0e\0\0\0", b"\xf8", b"\x01",
        literals.packed(2, 2, 17) + b"\x01", b"\x00", b"\x00\x81", b"\0\xff\x02\0",
        b"\0\x80\0x", b"\0\x01\x54", b"\0\x01\x54\x24", b"\0\x01\x54\0\x20",
        b"\0\x01\x54\0\0\x35", b"\0\x01\x54\0\0\0\0", b"\0\x01\x54\0\0\0\x02",
    ]
    for i, fault in enumerate(faults):
        yield Trial(f"fault{i}", (first, compressed(fault), first))

    for bits in (56, 57, 63):
        for rle in (False, True):
            case = sequences.boundary(bits, rle)
            yield Trial(f"boundary{bits}-{rle}", (record(case),), 2 * LIMIT, 2 * LIMIT - 1)

    # A nonempty ring, different physical split points, reuse and
    # zero-literal repeat offsets. Run matches over previously produced bytes.
    for i in range(192):
        n, ll, of, ml = rng.randint(1, 10), rng.randrange(5), rng.randrange(6), rng.randrange(16)
        data = rng.randbytes(n * ll + rng.randrange(3))
        opt = sequences.repeat(n, (ll, of, ml), high=bool(i % 2))
        seed = header(0, 67, False) + rng.randbytes(67)
        middle = header(1, i % 21, False) + b"Z"
        shared = sequences.Case(sequences.header(n, 0xfc | (i % 4)), opt.source[3:])
        yield Trial(f"reuse{i}", (seed, record(opt, literal=data), middle, record(shared, literal=data)),
                    601, rng.randrange(601))

    # Reach both state readers using real entropy-coded sequences.
    # A section error stops this session so a stale table cannot be reused.
    for i in range(64):
        n = 1 + i % 4
        block = sequences.generated(0xa8 if i % 3 else 0, n, rng)
        raw = record(block, literal=rng.randbytes(48))
        seq = sequences.Session()
        seq.parse(block.header)
        if seq.decode(block.source, Counter()):
            raise ValueError("malformed generated sequence data")
        cap = 512 + sum(m for _, m, _ in seq.sequences)
        yield Trial(f"coded{i}", (raw,), cap, cap - 9)
        if i < 8:
            for cut in range(len(block.source)):
                prefix = sequences.Case(block.header, block.source[:cut])
                yield Trial(f"cut{i}-{cut}", (record(prefix),), cap, cap - 9)


def transfers():
    # Seed bytes are part of the live prefix. A failed read can leave
    # the first range written and the second zeroed. Retry and then
    # issue a run, which must retain every byte of the live prefix.
    fill = bytes((i * 97 + 11) % 256 for i in range(71))
    seed = header(0, 11, False) + b"keep prefix"
    for end in (1, 2, 15, 16, 17, 31, 32, 33, 70, 71, 72):
        cap = 157
        head = cap - 11 - end
        for n in sorted({0, 1, max(end - 1, 0), end, end + 1, 70, 71}):
            if n > 71:
                continue
            retry = header(0, 31, False) + fill[:31] + b"keep"
            yield Trial(f"split-{end}-{n}", (seed, header(0, len(fill)) + fill[:n], retry,
                                            header(1, 17) + b"\x7ftrailing"), cap, head)
    for width in (0, 1, 2, 31, 32, 33, 128):
        for head in (0, 1, 128):
            # Leave only the ring's one mandatory unused byte.
            yield Trial(f"full-{width}-{head}", (header(1, width, False), header(1, width) + b"!",
                                                  header(0, 128 - width) + bytes(range(128))), 129, head)
