"""Expect one actual len_and_friends call, including slow-path continuation."""
from collections import Counter
from dataclasses import replace
from struct import pack

from deflate_wire import DIST, FIXED
import inflate_payload_cases as raw
import inflate_payload_inputs as inputs
from inflate_payload_inputs import DEEP_LIT, DEEP_DIST, TIGHT_LIT, TIGHT_DIST, Wire, token
import inflate_sweep_inputs as sweeps


def expected(job, l, d, lw, dw, stats):
    reader = raw.Cursor(job)
    start = filled = len(job.prefix)
    output = bytearray(job.prefix + bytes([0x9d]) * job.room)
    have = min(job.size, len(job.history))

    def finish(mode, rc, error, length=0, offset=0, was=0, extra=0, back=0):
        stats["stop_" + raw.MODES[mode]] += 1
        stats["written"] += filled - start
        short = mode in (raw.LEN, raw.LEN_EXT, raw.DISTANCE, raw.DIST_EXT)
        head = pack("<BBB5I", mode, rc, error, length, offset, was, extra, back)
        return head + reader.state(short) + pack("<I", filled - start) + output[start:]

    if len(job.data) >= 15 and job.room >= 260:
        stats["fast"] += 1
        filled, mode, error = raw.sweep(job, reader, l, d, lw, dw, output, stats)
        if mode != raw.LEN:
            stats["fast_only"] += 1
            return finish(mode, raw.CONTINUE, error)
        stats["fast_to_slow"] += 1
    else:
        stats["slow_only"] += 1

    length = offset = was = extra = 0
    while True:
        stats["decisions"] += 1
        fields = raw.decision(reader, l, d, lw, dw, stats, length, offset, was, extra)
        mode, rc, error, length, offset, was, extra, back = fields
        stats["symbols"] += 1 + int(mode in (raw.DISTANCE, raw.DIST_EXT, raw.MATCH) or error == raw.DISTANCE_CODE)
        room = len(output) - filled
        if not room:
            stats["full"] += 1
            return finish(*fields)
        if mode == raw.LIT:
            stats["literals"] += 1
            output[filled] = length
            filled += 1
        elif mode == raw.MATCH:
            if offset > filled + have:
                stats["too_far"] += 1
                return finish(raw.BAD, raw.ERROR, raw.TOO_FAR, *fields[3:])
            stats["matches"] += 1
            size = min(room, length)
            filled = raw.expand(job, output, filled, offset, size, stats)
            length -= size
            if length:
                stats["partial"] += 1
                return finish(mode, rc, error, length, offset, was, extra, back)
        else:
            return finish(*fields)


def group(l, d, jobs):
    stats = Counter()
    requests, answers = bytearray(), bytearray()
    if bool(l) != bool(d):
        raise ValueError("both trees must be present")
    a, b = (l, d) if l else (FIXED, DIST)
    lw, dw = (min(max(a) or 1, 10), min(max(b) or 1, 9)) if l else (9, 5)
    for job in jobs:
        stats["cases"] += 1
        requests.extend(job.for_dispatch())
        answers.extend(expected(job, a, b, lw, dw, stats))
    return raw.blob(bytes(l)) + raw.blob(bytes(d)) + raw.blob(requests), bytes(answers), stats


def adjacent(l, d):
    for bits in range(8):
        for size in (0, 1, 2, 3, 5, 7, 14, 15, 16, 29, 30):
            for room in (0, 1, 2, 3, 4, 16, 31, 32, 33, 257, 258, 259, 260, 261, 262, 517, 519, 520, 521, 800):
                w = Wire()
                for _ in range(3):
                    w.symbol(l, 0).symbol(l, 1).symbol(l, 285).symbol(d, 1)
                w.symbol(l, 256)
                yield w.case(bits, size, room=room)


def tails(l, d):
    # A prior match populates was, extra and offset. Interrupt any
    # later leaf or either extra field without losing that history.
    for bits in range(8):
        for distance in (0, 29):
            for missing in ((False, True) if distance else (False,)):
                w = token(l, d, (1,), 285, 0, 0, 0)
                w.symbol(l, 0).symbol(l, 284).put(31, 5)
                w.symbol(d, distance).put((1 << raw.distance_extra(distance)) - 1, raw.distance_extra(distance))
                w.symbol(l, 1).symbol(l, 256)
                for n in range((w.n + 7) // 8 + 1):
                    for room in (258, 259, 260, 261, 517, 518, 519, 520):
                        job = w.case(bits, n, room=room)
                        if distance:
                            yield replace(job, history=raw.HISTORY[260 + missing:], size=32768)
                        else:
                            yield job


def errors():
    for bits in range(8):
        for code in (286, 287):
            w = token(FIXED, DIST, (19,), 281, 0, 0, 0)
            w.symbol(FIXED, 61).symbol(FIXED, code)
            for n in (10, 14, 15):
                yield w.case(bits, n, room=259)
        for slot in (0, 30, 31):
            for room in (0, 1, 258, 259, 260):
                w = token(FIXED, DIST, (), 285, 0, slot, 0)
                yield w.case(bits, 15, room=room)


def groups():
    for name, l, d in (("fixed", (), ()), ("deep", DEEP_LIT, DEEP_DIST), ("tight", TIGHT_LIT, TIGHT_DIST)):
        a, b = (l, d) if l else (FIXED, DIST)
        yield name, l, d, adjacent(a, b)
        yield "cuts_" + name, l, d, tails(a, b)
    yield "refills", DEEP_LIT, DEEP_DIST, sweeps.thresholds()
    yield "errors", (), (), errors()
    yield "wrapped", (), (), (replace(job, room=n) for job in sweeps.circle() for n in (1, 17, 33, 259))
    for name, l, d, jobs in inputs.groups():
        if name in ("singleton", "no-distance", "one-distance"):
            yield name, l, d, (replace(job, room=room) for job in jobs for room in (0, 1, 4, 259, 260))
    for name, l, d, jobs in sweeps.groups():
        if name.endswith("-runs"):
            yield name, l, d, jobs


def probes():
    for b in range(8):
        for n in (14, 15):
            for room in (259, 260):
                wire = token(FIXED, DIST, (0, 1), 285, 0, 1, 0)
                wire.symbol(FIXED, 67).symbol(FIXED, 256)
                yield wire.case(b, n, room=room)
