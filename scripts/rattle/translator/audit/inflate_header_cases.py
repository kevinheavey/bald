"""Compare dynamic-block reads at every byte boundary and each rejected tree."""
from collections import Counter
from dataclasses import dataclass, field, replace
from functools import cached_property
from struct import pack, Struct
import zlib

import deflate_wire as wire
from deflate_cases import exact
import inflate_table_cases as tables
from inflate_match_cases import stored
from inflate_trailer_cases import GUARD, RESULT, Session


TYPE, NAMES, LENLENS, CODELENS, READY, BAD, DONE = range(7)
STREAM = Struct("<6BQ3I")
CHECKED = Struct("<4BQI")
COUNTERS = Struct("<5H320H288H")
COUNTS = b"too many length or distance symbols"
ALPHABET = b"invalid code lengths set"
REPEAT = b"invalid bit length repeat"
EOB = b"invalid code -- missing end-of-block"
LENS = b"invalid literal/lengths set"
DISTS = b"invalid distances set"


@dataclass
class Header:
    phase: int = TYPE
    bits: int = 0
    word: int = 0
    used: int = 0
    ncode: int = 0
    nlen: int = 0
    ndist: int = 0
    have: int = 0
    entries: int = 0
    lens: list = field(default_factory=lambda: [0] * 320)
    work: list = field(default_factory=lambda: [0] * 288)
    built: list = field(default_factory=list)
    message: bytes = b""
    waits: int = -1

    def table(self, seq):
        kind = len(self.built)
        case = tables.Case(kind, seq, tables.ROOT[kind])
        table = tables.oracle(case, Counter())
        if table.status != tables.OK:
            if table.status != tables.INVALID:
                raise ValueError("unexpected capacity failure")
            self.message = (ALPHABET, LENS, DISTS)[kind]
            return False
        self.built.append(table)
        written = [x for x in table.work if x != tables.PAD]
        self.work[:len(written)] = written
        self.entries = self.entries + table.used if kind == tables.DIST else table.used
        return True

    @property
    def roots(self):
        lt = min(2, len(self.built))
        dt = 3 if len(self.built) == 3 else 0
        return self.built[lt - 1].root if lt else 0, self.built[2].root if dt else 0, lt, dt

    @property
    def counts(self):
        return COUNTERS.pack(self.ncode, self.nlen, self.ndist, self.have, self.entries, *self.lens, *self.work)

    @cached_property
    def tables(self):
        if self.phase != READY:
            return b""
        return b"".join(b"".join(tables.CELL.pack(*c) for c in t.cells[:t.used]) + bytes(4 * (t.capacity - t.used))
                        for t in self.built)

    def snapshot(self, extra, slack):
        kind = self.bits + 64 * (self.phase != TYPE) + 256 * (self.phase == READY)
        header = STREAM.pack(self.phase, self.bits, *self.roots, self.word, kind, extra, slack)
        return header + self.counts + self.tables

    @cached_property
    def checked(self):
        msg = self.message + b"\0" if self.message else b""
        header = CHECKED.pack(self.phase, self.bits, *self.roots[:2], self.word, self.used)
        return header + self.counts + bytes([len(msg)]) + msg + self.tables


def lengths(h, reader, stats):
    if reader.read(3) != 5:
        raise ValueError("expected final dynamic header")
    h.phase = NAMES
    shape = reader.read(14)
    h.nlen, h.ndist, h.ncode = 257 + (shape & 31), 1 + (shape >> 5 & 31), 4 + (shape >> 10)
    if h.nlen > 286 or h.ndist > 30:
        h.message = COUNTS
        return
    h.phase = LENLENS
    for index in wire.ORDER[:h.ncode]:
        h.lens[index] = reader.read(3)
        h.have += 1
    h.have = 19
    if not h.table(tuple(h.lens[:19])):
        return
    alpha = wire.Alphabet(h.lens[:19], meta=True) if any(h.lens[:19]) else None
    h.phase = CODELENS
    h.have = 0
    while h.have < h.nlen + h.ndist:
        mark = reader.pos
        h.waits = -1
        try:
            # Empty metadata still constructs two one-bit invalid
            # entries. CodeLens reads their val (zero), ignoring op.
            sym = alpha.symbol(reader) if alpha else reader.read(1) * 0
            h.waits = sym
            end = reader.pos
            n = reader.read({16: 2, 17: 3, 18: 7}.get(sym, 0))
        except ValueError:
            reader.pos = mark
            raise
        h.waits = -1
        value, count = sym, 1
        if sym == 16:
            if h.have == 0:
                # Peeked two bits, removed only the Huffman code.
                h.used = (reader.pos + 7) // 8
                reader.pos = end
                h.message = REPEAT
                return
            value, count = h.lens[h.have - 1], n + 3
        elif sym >= 17:
            value, count = 0, n + (3 if sym == 17 else 11)
        if sym >= 16:
            stats[f"op.{sym}"] += 1
        if h.have + count > h.nlen + h.ndist:
            h.message = REPEAT
            return
        h.lens[h.have:h.have + count] = [value] * count
        h.have += count
    if not h.lens[256]:
        h.message = EOB
        return
    if h.table(tuple(h.lens[:h.nlen])) and h.table(tuple(h.lens[h.nlen:h.have])):
        h.phase = READY


def parse(data, stats):
    reader = wire.Bits(data)
    h = Header()
    try:
        lengths(h, reader, stats)
        h.used = h.used or (reader.pos + 7) // 8
    except ValueError as e:
        if str(e) != "short DEFLATE field":
            raise
        h.used = len(data)
    if h.message:
        h.phase = BAD
    h.bits = 8 * h.used - reader.pos
    h.word = int.from_bytes(data[reader.pos // 8:h.used], "little") >> (reader.pos % 8)
    return h


@dataclass(frozen=True)
class Member:
    name: str
    raw: bytes
    data: bytes
    seed: bytes = b""
    message: bytes = b""

    @cached_property
    def prefix(self):
        return b"\x78\x9c" + (stored(self.seed) if self.seed else b"")

    @cached_property
    def member(self):
        data = self.seed + self.data
        return self.prefix + self.raw + pack(">I", zlib.adler32(data))

    @cached_property
    def wire(self):
        return self.member + zlib.compress(b"second member")

    @cached_property
    def state(self):
        state = parse(self.raw, Counter())
        if state.message != self.message or state.phase != (BAD if self.message else READY):
            raise ValueError((self.name, self.message, state.message, state.phase))
        if self.message:
            try:
                zlib.decompress(self.member)
            except zlib.error:
                return state
            raise ValueError("invalid fixture decoded")
        buf = bytearray(len(self.data) + len(self.seed))
        blocks = wire.walk(self.member[2:-4], buf, Counter())
        if (blocks[-1].produced != len(buf) or buf != self.seed + self.data or exact(self.member, 15) != buf):
            raise ValueError("invalid output fixture")
        return state


def one(item, cut, stats):
    size = len(item.prefix)
    count = len(item.seed)
    steps = []
    answer = bytearray()

    def record(flush, end, cap, h, status, total, output=b""):
        steps.append((flush, end, cap))
        used = size + h.used
        if len(output) > cap or used > end:
            raise ValueError("invalid trace")
        answer.extend(RESULT.pack(status, used, total, len(h.message)) + h.message)
        answer.extend(h.snapshot(end - used, cap - len(output)))
        answer.extend(GUARD + output + GUARD * (cap - len(output) + 1))
        stats["calls"] += 1
        stats[f"phase.{h.phase}"] += 1
        stats[f"rc.{status}"] += 1
        stats[f"pending.{h.bits}"] += 1

    # The first call consumes the zlib header and an optional stored
    # block. No bits of the dynamic block are buffered yet.
    record(0, size, count, Header(), 0, count, item.seed)
    end = len(item.wire)
    full = item.state
    short = cut < full.used
    h = parse(item.wire[size:size + cut], stats)
    if short:
        if h.phase in (BAD, READY) or h.used != cut:
            raise ValueError("early terminal state")
        record(6, size + cut, 0, h, 0 if cut else -5, count)
        record(6, size + cut, 0, h, -5, count)
        stats["short"] += 1
        if h.waits != -1:
            stats[f"waiting.{h.waits}"] += 1
        stop = end
    else:
        if h != full:
            raise ValueError("read past dynamic header")
        stop = size + cut
    record(6, stop, 0, full, -3 if full.message else 0, count)
    if full.message:
        stats[full.message.decode()] += 1
        record(4, end, 17, full, -3, count)
        record(0, end, 0, full, -3, count)
    else:
        done = replace(full, phase=DONE, used=len(item.raw) + 4, bits=0, word=0)
        total = count + len(item.data)
        record(4, end, len(item.data), done, 1, total, item.data)
        record(4, end, 7, done, 1, total)
    stats["sessions"] += 1
    query = Session(15, item.data, item.wire, 0, tuple(steps)).request()
    strict = pack("<II", end - size, cut) + item.wire[size:]
    outcomes = (h.checked * 2 if short else b"") + full.checked
    stats["checked_calls"] += 3 if short else 1
    return query, answer, strict, outcomes


def all_cuts(item):
    for i in range(item.state.used + 1):
        yield i
    yield len(item.wire) - len(item.prefix)


def batch(items):
    stats = Counter()
    request, answer, strict, checked = (bytearray() for _ in range(4))
    for item in items:
        stats["members"] += 1
        if item.state.entries == 1924:
            stats["both_maxima"] += 1
        if item.state.message:
            stats["invalid_members"] += 1
        for cut in all_cuts(item):
            query, expected, projection, outcomes = one(item, cut, stats)
            request += query
            answer += expected
            strict += projection
            checked += outcomes
    return request, answer, strict, checked, stats
