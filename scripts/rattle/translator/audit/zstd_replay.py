"""Independent byte-oriented model for the bounded Zstd fallback."""
from dataclasses import dataclass
from struct import Struct, pack, unpack_from

from shard_cases import HEADER, LITERAL, OWNED, MISSING, DECLINED
import zstd_native_cases as native
import zstd_reads

MAX = (1 << 64) - 1
MAX_SIZE = 1 << 32
ROW = Struct("<BQQQ")
OK, WRONG, SHORT, INIT, READ, SKIP, FRAME, BAD = 0, 1, 2, 3, 4, 5, 6, 9


def blob(data):
    return pack("<Q", len(data)) + data


def span(data, start=0):
    size, = unpack_from("<Q", data, start)
    end = start + 8 + size
    if end > len(data):
        raise ValueError("truncated byte vector")
    return data[start + 8:end], end


def plan(size, written, wire, pos=0):
    if not (0 <= size <= MAX_SIZE and 0 <= written <= MAX and 0 <= pos <= len(wire)):
        raise ValueError("out of scope size or position")
    n = len(wire) - pos
    if not n or written > size:
        return int(written != size), 0
    if n >= 8 and 0x50 <= wire[pos] <= 0x5f and wire[pos + 1:pos + 4] == b"\x2a\x4d\x18":
        amount = int.from_bytes(wire[pos + 4:pos + 8], "little") + 8
        return (SKIP, amount) if amount <= n else (SHORT, 0)
    return FRAME, size + 1 - written


def walk(size, wire, rows):
    pos = written = 0
    for i, (code, end, made, bound) in enumerate(rows):
        action, amount = plan(size, written, wire, pos)
        bad = (BAD, pos, written, i)
        if (bound != amount or not pos <= end <= len(wire) or not written <= made <= size + 1):
            return bad
        if action == SKIP:
            if (code, end, made) != (SKIP, pos + amount, written):
                return bad
        elif action == FRAME:
            if (code == INIT and made == written) or code == READ:
                return (code if i + 1 == len(rows) else BAD), end, made, i + 1
            if code != FRAME or pos == end:
                return bad
        else:
            return bad
        pos, written = end, made
    terminal, _ = plan(size, written, wire, pos)
    return (terminal if terminal <= SHORT else BAD), pos, written, len(rows)


def proposals():
    def action(size, written, wire):
        return (pack("<BQ", 2, size) + blob(wire) + pack("<Q", written),
                pack("<BQ", *plan(size, written, wire)))

    def trace(size, wire, rows):
        return (pack("<BQ", 1, size) + blob(wire) + pack("<Q", len(rows)) + b"".join(ROW.pack(*r) for r in rows),
                ROW.pack(*walk(size, wire, rows)))

    for tag in [0x4f, *range(0x50, 0x60), 0x60]:
        for n in (0, 1, 3, 4, 0xff, 0x100, 0xff00ff00, 0xffffffff):
            wire = pack("<II", 0x184d2a00 + tag, n) + b"xyz"
            for cut in [0, 1, 7, 8, 9, 11]:
                for size in (0, 1, MAX_SIZE):
                    for made in sorted({0, size, size + 1, MAX}):
                        yield action(size, made, wire[:cut])
    for bit in range(32):
        wire = pack("<II", 0x184d2a50 ^ (1 << bit), 0)
        yield action(0, 0, wire)
    base = native.skip(3)
    for size in (0, 1, 11, MAX_SIZE):
        for start in (b"", base, base + b"abc", base + base, base + base[:-1]):
            first = [(SKIP, len(base), 0, len(base))] if start.startswith(base) else []
            yield trace(size, start, [])
            yield trace(size, start, first)
            pos = len(base) if first else 0
            for code in (0, INIT, READ, SKIP, FRAME, 9, 255):
                for end in sorted({0, pos, pos + 1, len(start), len(start) + 1, MAX}):
                    for made in sorted({0, 1, size, size + 1, size + 2, MAX}):
                        for count in sorted({0, len(base), size + 1, MAX}):
                            rows = first + [(code, end, made, count)]
                            yield trace(size, start, rows)
                            if code in (INIT, READ):
                                yield trace(size, start, rows + [(FRAME, end, made, count)])
    # Two frames allow regressions of both cursors after a nonempty prefix.
    for made in (0, 1, 2, 3, MAX):
        for pos in (0, 1, 2, 3):
            for limit in (1, 2, 3):
                yield trace(2, b"ab", [(FRAME, 1, 1, 3), (FRAME, pos, made, limit)])


def direct(record, size):
    ok, used = unpack_from("<BQ", record)
    error, at = span(record, 9)
    output = record[at:]
    if (ok > 1 or bool(error) == bool(ok) or used > size or (not ok and used) or len(output) != size):
        raise ValueError("invalid decode_all observation")
    return used if ok else None, error.decode(), output


@dataclass(frozen=True)
class Result:
    route: int
    calls: list
    fixed: bytes
    rows: list
    data: bytes
    cuts: list
    reads: list
    terminal: tuple | None
    request: bytes
    expected: bytes


def checked(case, header, output, record):
    status = HEADER.unpack_from(header)[0]
    message = header[HEADER.size:]
    size, n = case.size, len(case.wire)
    raw, at = span(record)
    journal = record[at:]
    fixed, at = span(journal)
    count, = unpack_from("<Q", journal, at)
    if count > len(journal) // ROW.size:
        raise ValueError("incomplete rows")
    at += 8
    rows = [ROW.unpack_from(journal, at + i * ROW.size) for i in range(count)]
    cuts, reads, at = zstd_reads.parse(journal, at + count * ROW.size, count)
    data, end = span(journal, at)
    if end != len(journal):
        raise ValueError("trailing frame log")

    log = list(native.events(raw))
    route = native.native(size, n)
    bulk, steps = None, []
    if route == 1 and log:
        event, = log
        bulk = event.value if event.ok else None
    elif route == 2:
        steps = [event.row() for event in log]
    _, proposed = native.exchange(size, n, bulk, steps)
    choice = native.ANSWER.unpack(proposed)[-1]
    accepted = output if choice == 2 else b""
    if choice == 2 and (status or message):
        raise ValueError((case.name, "native results disagree"))
    if choice < 2:
        if log or status != (OWNED if choice == 0 else LITERAL):
            raise ValueError((case.name, "outer check"))
    else:
        expected = HEADER.pack(0 if choice == 2 else DECLINED, 0, 0)
        native.checked(case, raw, expected, accepted)
    if bool(fixed) != (choice == 3):
        raise ValueError((case.name, "wrong direct gate"))
    streaming = choice >= 3
    if fixed:
        made, _, dst = direct(fixed, size)
        if made == size:
            streaming = False
            if status or message or dst != output:
                raise ValueError((case.name, "exact direct bytes"))

    terminal = None
    if not streaming:
        if rows or data:
            raise ValueError((case.name, "unwanted extra decode"))
    else:
        terminal = walk(size, case.wire, rows)
        code, pos, written, stop = terminal
        if code == BAD or stop != count or written != len(data):
            raise ValueError((case.name, "wrong step", terminal, rows[max(stop - 1, 0):stop + 2]))
        if code == OK:
            valid = not status and not message and output == data and pos == n and written == size
        elif code == WRONG:
            valid = (status == OWNED and message == f"decompressed size {written} does not match header's {size}".encode())
        elif code == SHORT:
            valid = status == MISSING and message == b"truncated zstd skippable frame"
        else:
            valid = code in (INIT, READ) and status == OWNED and message.startswith(b"zstd: ")
        if not valid:
            raise ValueError((case.name, "terminal", terminal, status, message[:256]))

    zstd_reads.check(n, rows, cuts, reads)
    key = pack("<BQ", 0, size) + blob(case.wire) + pack("<QQ", MAX if bulk is None else bulk, len(steps))
    request = key + b"".join(native.STEP.pack(*r) for r in steps) + blob(accepted)
    expected = bytes((choice, status)) + blob(message) + blob(output) + journal + bytes([streaming])
    if streaming:
        expected += ROW.pack(*terminal)
    return Result(choice, log, fixed, rows, data, cuts, reads, terminal, request, expected)
