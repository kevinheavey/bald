"""Locate FSE tables in compressed frames and truncate only the inner descriptions."""
from collections import Counter
from dataclasses import dataclass
from struct import calcsize, unpack_from

from codec_verdict import compare
from miniz_trace import observe
from ruzstd_bits_frames import TARGETS, block, compact
from ruzstd_cases import SHARD, requests, validate
from ruzstd_fse_cases import Case, parse
from ruzstd_steps import Oracle, STATE, complete_requests, inspect_complete


@dataclass(frozen=True)
class Description:
    name: str
    item: tuple
    begin: int
    end: int
    log: int
    limit: int
    used: int

    @property
    def raw(self):
        return self.item[2][self.begin:self.end]

    def truncate(self, n):
        # Keep one final compressed block and its checksum. Update the
        # advertised block length so the inner parser sees exactly n bytes.
        data = self.item[2]
        if not 0 <= n < self.used:
            raise ValueError(n)
        if self.name == "weights":
            # Recompute the four-byte literal header and the count that
            # bounds the description of the Huffman weights. Keep the
            # separate sequence section intact.
            header = int.from_bytes(data[9:13], "little") % (1 << 18)
            first = (header | (1 + n) << 18).to_bytes(4, "little")
            body = first + bytes([n]) + self.raw[:n] + data[self.end:-4]
        else:
            body = data[9:self.begin + n]
        return SHARD + block(len(body) << 3 | 5) + body + data[-4:]

    def invalid(self):
        data = self.item[2]
        for n in range(self.used):
            _, _, _, error = parse(self.raw[:n], self.log, self.limit, Counter())
            if not error.startswith("NotEnoughRemainingBits"):
                raise ValueError((self.name, n, "expected short table", error))
            yield "short", self.truncate(n), f"GetBitsError({error})"
        for width in range(self.log + 1, 21):
            wrong = bytearray(data)
            wrong[self.begin] = (wrong[self.begin] & 0xf0) | (width - 5)
            yield "log", bytes(wrong), f"AccLogTooBig {{ got: {width}, max: {self.log} }}"


def descriptions(items):
    """Parse the two generated one-block frames' actual literal and sequence offsets."""
    for i, item in enumerate(items):
        wire = item[2]
        last = len(wire) - 4
        header = int.from_bytes(wire[9:13], "little")
        if (wire[:6] != SHARD or wire[6:9] != block((last - 9) << 3 | 5)
                or header & 15 != 10 or 13 + (header >> 18) > last):
            raise ValueError("review entropy frame header")
        # Four Huffman streams, 14-bit regenerated and compressed sizes.
        end = 13 + (header >> 18)
        if i == 0:
            if not 1 <= wire[13] <= 127 or wire[end:last] != b"\x00":
                raise ValueError("expected FSE-compressed weights")
            pos = 14
            layout = [("weights", 6, 255)]
        else:
            if wire[13] < 128 or not 128 <= wire[end] < 255 or wire[end + 2] != 0xa8:
                raise ValueError("expected three FSE-coded sequence tables")
            pos = end + 3
            end = last
            layout = [("literal_length", 9, 35), ("offset", 8, 31), ("match_length", 9, 52)]
        for name, log, limit in layout:
            _, _, n, error = parse(wire[pos:end], log, limit, Counter())
            if error or not n or (not i and n >= wire[13]):
                raise ValueError((name, "expected FSE table", error, n))
            yield Description(name, item, pos, end, log, limit, n)
            pos += n


def examples():
    items = list(compact())[:2]
    tables = list(descriptions(items))
    if len(tables) != 4:
        raise ValueError("expected four tables")
    return items, tables


def prefixes():
    for table in examples()[1]:
        # Use the actual slice supplied to the reader, including any
        # subsequent tables. A final short code can need one more bit.
        for n in range(table.used + 2):
            yield Case(table.raw[:n], maximum=table.log, limit=table.limit)
        yield Case(table.raw, maximum=table.log, limit=table.limit, reuse=True)


def trace(work, app, gdb, items, tables):
    # Reviewed x86-64-v3 entry registers for build_decoder(self, slice, max_log).
    # Check every observed prefix against its source and the actual max_symbol.
    fields = ["$rdx", "(unsigned char)$rcx", "*(unsigned char*)($rdi+72)"]
    fields += [f"($rdx > {i} ? *(unsigned char*)($rsi+{i}) : 0)" for i in range(16)]
    targets = {"fse": (TARGETS["fse"], fields)}
    hits, output = observe(work, app, gdb, requests(items), targets)
    validate(items, output)
    if len(hits) != len(tables):
        raise ValueError(("wrong FSE count", hits))
    for hit, t in zip(hits, tables, strict=True):
        size, width, limit, *raw = map(int, hit.split()[1:])
        if (size, width, limit, bytes(raw)) != (len(t.raw), t.log, t.limit, t.raw[:16].ljust(16, b"\0")):
            raise ValueError(("different compressed table", t.name, hit))
    print("observed FSE slices", [(t.name, len(t.raw), t.used) for t in tables], flush=True)


def invalid(tables, op):
    for t in tables:
        for mode, wire, error in t.invalid():
            why = f"FSETableError({error})"
            if t.name == "weights":
                note = f"DecompressLiteralsError(HuffmanTableError({why}))"
            else:
                note = f"DecodeSequenceError({why})"
            item = (t.name + "_" + mode, op, t.item[1], wire, None)
            yield item, "Failed to parse block header: " + note


def examine(items, messages, answers):
    inspect_complete(items, answers)
    stats = Counter()
    pos = 0
    empty = Oracle().checksum(b"", 0)
    for (name, op, size, _, _), message in zip(items, messages, strict=True):
        if op == 7:
            pos += 1
        else:
            status, n = unpack_from("<BI", answers, pos)
            note = answers[pos + 5:pos + 5 + n].decode()
            pos += 5 + n
            state = unpack_from(STATE, answers, pos)
            if status != 1 or message != note or state != (0, 9, 0, 0, 0, 0, 0, 1, empty):
                raise ValueError((name, "different cursor or nested error", state, message, note))
            pos += calcsize(STATE)
        if answers[pos:pos + size + 2] != b"\xa7" * (size + 2):
            raise ValueError((name, "wrote through failed entropy block"))
        pos += size + 2
        stats[name] += 1
    return stats


def exercise(work, programs, gdb):
    items, tables = examples()
    if gdb:
        trace(work, programs["strict"], gdb, items, tables)
    for op in (8, 7):
        damaged, messages = zip(*invalid(tables, op), strict=True)
        compare(programs, "FSE_" + ("decode_all" if op == 8 else "validator"), complete_requests(damaged),
                lambda out: examine(damaged, messages, out), len(damaged))
