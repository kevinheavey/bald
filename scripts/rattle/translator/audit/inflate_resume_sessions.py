"""Chunked payloads. Predict each new invocation from the previous result."""
from collections import Counter
from dataclasses import dataclass, replace
from struct import calcsize, pack, unpack
from zlib import adler32

from deflate_wire import DIST, FIXED
import inflate_payload_cases as raw
import inflate_sweep_inputs as sweeps
from inflate_payload_inputs import DEEP_DIST, DEEP_LIT, TIGHT_DIST, TIGHT_LIT, Wire, token


@dataclass(frozen=True)
class Registers:
    mode: int = raw.LEN
    length: int = 0
    offset: int = 0
    was: int = 0
    extra: int = 0
    back: int = 0

    def header(self, error):
        return pack("<BBB5I", self.mode, raw.ERROR if error else raw.PAUSE, error,
                    self.length, self.offset, self.was, self.extra, self.back)


@dataclass(frozen=True)
class Session:
    original: raw.Case
    # Each pair is the total number of bytes exposed so far and the
    # size of the next fresh output region. Retry any unconsumed suffix.
    calls: tuple
    window: int = 256


def pending(state, reader, d, dw, stats):
    start = reader.used

    def current(mode):
        return replace(state, mode=mode, back=state.back + reader.used - start)

    if state.mode == raw.LEN_EXT:
        n = reader.read(state.extra)
        if n is None:
            return state, 0
        k = state.length + n
        state = replace(state, length=k, was=k, mode=raw.DISTANCE)
    if state.mode == raw.DISTANCE:
        stats["resumed_symbol"] += 1
        k = reader.symbol(d, stats, "distance", dw)
        if k is None:
            return current(raw.DISTANCE), 0
        if k < 0 or k > 29:
            return current(raw.BAD), raw.DISTANCE_CODE
        state = replace(state, mode=raw.DIST_EXT, offset=raw.DISTANCES[k], extra=raw.distance_extra(k))
    if state.mode == raw.DIST_EXT:
        n = reader.read(state.extra)
        if n is None:
            return current(raw.DIST_EXT), 0
        state = replace(state, mode=raw.MATCH, offset=state.offset + n)
    if state.mode not in (raw.LIT, raw.MATCH):
        raise ValueError(("unexpected pending mode", state))
    return current(state.mode), 0


def dispatch(job, l, d, lw, dw, old, stats):
    r = raw.Cursor(job)
    start = p = len(job.prefix)
    out = bytearray(job.prefix + bytes([0x9d]) * job.room)
    have = min(job.size, len(job.history))

    def stop(t, error=0):
        short = t.mode in (raw.LEN, raw.LEN_EXT, raw.DISTANCE, raw.DIST_EXT)
        cursor = r.state(short)
        n, bits, hold = unpack("<IBQ", cursor)
        if bits >= 15 or (bits >= 8 and not short):
            raise ValueError(("impossible buffered suffix", bits, t))
        stats["stop_" + raw.MODES[t.mode]] += 1
        stats["consumed"] += n
        stats["written"] += p - start
        if error:
            stats[f"error_{error}"] += 1
        reply = t.header(error) + cursor + pack("<I", p - start) + out[start:]
        return reply, t, n, bits, hold, bytes(out[:p])

    def emit(t):
        nonlocal p
        room = len(out) - p
        if room == 0:
            stats["full"] += 1
            return None, t, 0
        if t.mode == raw.LIT:
            out[p] = t.length
            p += 1
            return t, None, 0
        if t.mode == raw.MATCH:
            if t.offset > p + have:
                return None, replace(t, mode=raw.BAD), raw.TOO_FAR
            n = min(t.length, room)
            p = raw.expand(job, out, p, t.offset, n, stats)
            after = replace(t, length=t.length - n)
            if after.length:
                stats["partial"] += 1
                return None, after, 0
            return after, None, 0
        raise ValueError(("not a write", t))

    if old.mode != raw.LEN:
        st, error = pending(old, r, d, dw, stats)
        if st.mode not in (raw.LIT, raw.MATCH):
            return stop(st, error)
        old, end, error = emit(st)
        if end is not None:
            return stop(end, error)

    used = max(0, (r.used - job.initial + 7) // 8)
    if len(job.data) - used >= 15 and len(out) - p >= 260:
        stats["fast"] += 1
        stats["fast_after_write"] += int(p > start)
        stats["fast_wide"] += int(job.initial >= 8 and not r.used)
        current = replace(job, prefix=bytes(out[:p]), room=len(out)-p)
        p, mode, error = raw.sweep(current, r, l, d, lw, dw, out, stats)
        if mode != raw.LEN:
            stats["fast_stop"] += 1
            return stop(replace(old, mode=mode), error)
        stats["fast_to_slow"] += 1
    else:
        stats["slow_entry"] += 1

    while True:
        fields = raw.decision(r, l, d, lw, dw, stats, old.length, old.offset, old.was, old.extra)
        mode, _, error, *values = fields
        stats["symbols"] += 1 + int(mode in (raw.DISTANCE, raw.DIST_EXT, raw.MATCH) or error == raw.DISTANCE_CODE)
        st = Registers(mode, *values)
        if mode not in (raw.LIT, raw.MATCH):
            return stop(st, error)
        old, end, error = emit(st)
        if end is not None:
            return stop(end, error)


def group(l, d, sessions, *, live_window=False):
    if bool(l) != bool(d):
        raise ValueError("both trees must be present")
    a, b = (l, d) if l else (FIXED, DIST)
    lw, dw = (min(max(a) or 1, 10), min(max(b) or 1, 9)) if l else (9, 5)
    req, reply, stats = bytearray(), bytearray(), Counter()
    for session in sessions:
        stats["sessions"] += 1
        state = Registers()
        checksum = 1
        sent = taken = 0
        base = session.original
        bits, hold = base.initial, base.hold
        prefix, history = base.prefix, base.history
        for j, (stop, room) in enumerate(session.calls):
            if state.mode in (raw.TYPE, raw.BAD) or not sent <= stop <= len(base.data):
                raise ValueError(("invalid transition", state, sent, stop))
            sent = stop
            if j:
                stats["resume_" + raw.MODES[state.mode]] += 1
                stats[f"bits_{bits}"] += 1
                if state.mode == raw.MATCH and state.length <= 2:
                    stats[f"left_{state.length}"] += 1
            job = raw.Case(bits, hold, base.data[taken:stop], room, prefix, history, session.window)
            req.extend(pack("<I", j == 0))
            req.extend(job.for_dispatch(resumed=j != 0))
            got, state, n, bits, hold, produced = dispatch(job, a, b, lw, dw, state, stats)
            stats["calls"] += 1
            stats["unread"] += len(job.data) - n
            taken += n
            history = extend_history(history, session.window, produced)
            if live_window:
                checksum = adler32(produced, checksum)
                pos, have, window = replace(job, history=history).window()
                boundary = calcsize("<BBB6IBQ")
                reply.extend(got[:boundary] + pack("<III", checksum, pos, have) + window)
                got = got[boundary:]
                stats["adler_bytes"] += len(produced)
                stats["reset_window"] += int(len(produced) >= session.window)
                stats["wrap_window"] += int(len(produced) < session.window and pos < job.window()[0])
            reply.extend(got)
            prefix = b""
    return raw.blob(bytes(l)) + raw.blob(bytes(d)) + raw.blob(req), bytes(reply), stats


def boundaries(l, d):
    for initial in range(8):
        w = token(l, d, (0, 1), 284, 31, 0, 0)
        w.symbol(l, 1).symbol(l, 256)
        for n in range(1 + (w.n - 1) // 8):
            # Keep the last write pending, or stop in the middle of a
            # code. Give the resumed call a fresh fast or slow budget.
            for k in (0, 1, 2, 3, 258, 259):
                for room in (259, 260, 519):
                    yield Session(w.case(initial, 32), ((n, k), (n, 0), (32, room)))
        for n in (14, 15, 16):
            for k in (0, 1, 258, 259):
                for end in range(259, 263):
                    yield Session(w.case(initial, n), ((n, k), (n, end)))


def bytewise(l, d):
    for code in (257, 284, 285):
        for initial in range(8):
            w = token(l, d, (0, 1), code, (1 << raw.length_extra(code))-1, 12, 7)
            # These sessions supply one byte at a time. The ring wraps
            # while the match continues in the new output region.
            n = max(1, (w.n - initial + 7) // 8)
            w.symbol(l, 1).symbol(l, 256)
            for history in (65, 70, 73, 257, 493):
                visits = tuple((i, 2) for i in range(n)) + ((n, 3),)
                if history + 2 < raw.DISTANCES[12] + 7:
                    yield Session(replace(w.case(initial, n), history=raw.HISTORY[:history]), visits)
                else:
                    yield Session(replace(w.case(initial, 32), history=raw.HISTORY[:history]),
                                  visits + ((32, 260),))


def deep():
    l, d = DEEP_LIT, DEEP_DIST
    for b in range(8):
        w = token(l, d, (), 284, 31, 29, 8191)
        w.symbol(l, 0).symbol(l, 256)
        for n in range((w.n-l[0]-l[256]-b+7)//8):
            for have in (32767, 32768):
                origin = replace(w.case(b, 34), history=raw.HISTORY[:have])
                yield Session(origin, ((n, 513), (n, 0), (34, 513)), 32768)


def invalid():
    for bits in range(8):
        for slot in (29, 30, 31):
            w = token(FIXED, DIST, (), 284, 31, slot, 0)
            # Stop before the distance can be resolved.
            for n in range((FIXED[284] + 5 + 5 - bits + 7) // 8):
                for room in (0, 1, 260):
                    yield Session(w.case(bits, 31), ((n, room), (31, room)))
        for bad in (286, 287):
            w = token(FIXED, DIST, (4,), 285, 0, 0, 0)
            w.symbol(FIXED, bad)
            for n in (0, 1, 257, 258):
                for end in (259, 260, 261, 600):
                    yield Session(w.case(bits, 32), ((32, n), (32, end)))


def probes():
    # Resume one pending literal or match, then enter Len on each
    # side of its 15-byte and 260-byte test.
    for n in (14, 15):
        for limit in (259, 260):
            for k in (0, 258):
                w = token(FIXED, DIST, (4,), 285, 0, 0, 0)
                w.symbol(FIXED, 5).symbol(FIXED, 256)
                yield Session(w.case(0, n + 3), ((3, k), (n + (1 if not k else 3), limit + 1)))


def groups():
    for name, l, d in (("fixed", (), ()), ("deep", DEEP_LIT, DEEP_DIST), ("tight", TIGHT_LIT, TIGHT_DIST)):
        a, b = (l, d) if l else (FIXED, DIST)
        yield "threshold_" + name, l, d, boundaries(a, b)
        yield "bytewise_" + name, l, d, bytewise(a, b)
    yield "maximum_distance", DEEP_LIT, DEEP_DIST, deep()
    yield "invalid", (), (), invalid()
    yield "threshold_probes", (), (), probes()
    yield "refills", DEEP_LIT, DEEP_DIST, refills()
    yield "wide_prefixes", DEEP_LIT, DEEP_DIST, wide_prefixes()
    yield "long_history", (), (), long_history()


def wide_prefixes():
    # Leave eight through fourteen bits of a 15-bit length code at
    # input exhaustion. From ten on, the initial refill is skipped.
    for n in range(7):
        w = token(DEEP_LIT, DEEP_DIST, (), 284, 31, 0, 0)
        w.symbol(DEEP_LIT, 256)
        yield Session(replace(w.case(n, 16), history=b"x"), ((1, 260), (16, 260)))


def refills():
    # Each session exhausts input before its first length. Resume with
    # a pair of long-distance matches on either side of the refill limit.
    for job in sweeps.thresholds():
        yield Session(job, ((0, 0), (len(job.data), job.room)), job.size)


def extend_history(history, size, data):
    # On a write of at least a window Window::extend copies only
    # the last window, resetting next to zero. Otherwise retain
    # the physical rotation as well as the visible suffix.
    if not size:
        return b""
    if len(data) >= size:
        return data[-size:]
    return history + data


def long_history():
    # The block starts with a full, nonuniform 32 KiB history.
    # Mix maximum distances, overshooting small matches and a
    # non-power-of-two period. Split inside the two longest copies.
    size = 32768
    w = Wire()
    for _ in range(512):
        for slot, extra in ((29, 8191), (0, 0), (6, 2), (29, 8191)):
            w.symbol(FIXED, 285).symbol(DIST, slot).put(extra, raw.distance_extra(slot))
    w.symbol(FIXED, 256)
    n = (w.n + 7) // 8 + 15
    for chunk in (size - 1, size, size + 1, 256 * 1024 - 1, 256 * 1024, 256 * 1024 + 1):
        job = replace(w.case(0, n), history=raw.HISTORY + raw.HISTORY[:113])
        steps = [(n, chunk)] * ((512 * 4 * 258 - 1) // chunk + 1)
        yield Session(job, tuple(steps), size)
