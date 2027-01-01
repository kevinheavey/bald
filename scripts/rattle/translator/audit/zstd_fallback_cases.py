"""Actual native-to-Rust Zstd fallback cases for the release ELF reader."""
from dataclasses import dataclass, replace
from random import Random
from struct import pack

from shard_cases import Case, LITERAL, OWNED, MISSING, flip, rle_frame
from zstd_native_cases import skip
from zstd_replay import MAX, MAX_SIZE, INIT, READ, SHORT, WRONG, OK
from zstd_sinks import Independent
import ruzstd_cases
import ruzstd_literal_frames
import ruzstd_weights


@dataclass(frozen=True)
class Sample(Case):
    terminal: int | None = None
    prefix: bytes | None = None
    validator: tuple[bool, bytes] | None = None
    available: bytes | None = None
    route: int | None = None

    def retained(self, result):
        if self.route is not None:
            if result.route != self.route or not result.calls:
                raise ValueError((self.name, "wrong native fallback", result.route))
            if self.route == 3 and not self.code and result.terminal is not None:
                raise ValueError((self.name, "direct fallback did not finish"))
        if self.terminal is not None and (not result.terminal or result.terminal[0] != self.terminal):
            raise ValueError((self.name, "unexpected terminal", self.terminal, result.terminal))
        if result.terminal is not None:
            data = result.data
            if self.available is None:
                valid = data == self.prefix
            else:
                valid = data.startswith(self.prefix) and self.available.startswith(data)
            if not valid:
                raise ValueError((self.name, "wrong retained bytes", len(data)))

    def validate(self, header, output):
        super().validate(header, self.plain if self.op == 36 else output)
        if self.op == 36 and len(output) < 32:
            raise ValueError("missing fallback observation")


def observation(case):
    return replace(case, op=36, name=case.name + "-observed")


def validation(case):
    if case.code or case.validator is None:
        raise ValueError("need valid reader output and a separate validator decision")
    # Keep the entire validator destination, even on checksum error.
    valid, written = case.validator
    return replace(case, name=case.name + "-validator", op=37, first=int(valid), plain=written)


def samples():
    z = Independent()
    rng = Random(4123)

    def valid(name, raw, wire, *, native_rejects=False, terminal=None, validator=None):
        expected = z.decode(wire, len(raw))
        if expected != (None if native_rejects else raw):
            raise ValueError((name, "independent Zstd result"))
        return Sample(name, 2, 2, len(raw), wire, raw, terminal=terminal, prefix=raw, validator=validator)

    def error(name, size, wire, terminal=None, prefix=b"", *, available=None):
        if size > MAX_SIZE:
            code, message = OWNED, f"implausible decompressed size {size}"
        elif not wire:
            code, message = LITERAL, "missing zstd frame"
        elif terminal == SHORT:
            code, message = MISSING, "truncated zstd skippable frame"
        elif terminal == WRONG:
            code, message = OWNED, f"decompressed size {len(prefix)} does not match header's {size}"
        else:
            code, message = OWNED, "zstd: *"
            if z.decode(wire, min(size + 1, (4 << 20) + 128)) is not None:
                raise ValueError((name, "independent decoder accepted malformed frame"))
        return Sample(name, 2, 2, size, wire, code=code, message=message,
                      terminal=terminal, prefix=prefix, available=available)

    # These frames use one literal stream with a pair of FSE weight
    # decoders. The two final exits can each accept more than 255
    # weights. The next pair reaches TooManyWeights before the exit.
    def entropy():
        for table in ruzstd_weights.reader_inputs():
            yield f"weights-{table.size}-{table.total}", table.size, table.wire, table.plain, table.accepted_native
        for case in ruzstd_literal_frames.reader_inputs():
            yield *case, False

    for name, size, wire, raw, native_ok in entropy():
        route = 3 if size == 4 << 20 else 4
        if raw is None:
            yield replace(error(name, size, wire, READ), route=route)
            continue
        if native_ok:
            yield replace(valid(name, raw, wire, validator=(True, raw)), route=2)
            continue
        for suffix, data, damaged in (("", wire, False), ("-checksum", flip(wire), True)):
            case = valid(name + suffix, raw, data, native_rejects=True, terminal=OK if route == 4 else None,
                         validator=(not damaged, raw))
            yield replace(case, route=route)

    for length in (0, 1, MAX_SIZE, MAX_SIZE + 1, MAX):
        yield error(f"no-frame-{length}", length, b"")
    for n in (MAX_SIZE - 1, MAX_SIZE, MAX_SIZE + 1, MAX):
        yield error(f"huge-{n}", n, z.frame(b"abc"), WRONG if n <= MAX_SIZE else None, b"abc")
    empty, x, y = (z.frame(b) for b in (b"", b"x", b"y"))
    yield valid("empty", b"", empty, terminal=OK, validator=(False, b""))
    yield valid("many", b"x", empty * 128 + x + empty * 127, terminal=OK)
    yield valid("all-skips", b"", b"".join(skip(i, i) for i in range(16)), terminal=OK)
    yield error("at-bound", 1, x + b"unexpected", INIT, b"x")
    yield error("past-bound", 1, x + y + b"unexpected", WRONG, b"xy")
    yield error("at-skip", 1, x + skip(2)[:-1], SHORT, b"x")
    yield error("past-skip", 1, x + y + skip(2)[:-1], WRONG, b"xy")
    yield valid("after-bound", b"x", x + skip(2) + empty, terminal=OK)
    yield error("too-long-skip", 0, pack("<II", 0x184d2a50, 0xffffffff), SHORT, b"")
    for tag in range(16):
        block = skip(17, tag)
        yield valid(f"skip-{tag}", b"xy", block + x + block + empty + y + block, terminal=OK)
        yield error(f"skip-cut-{tag}", 2, x + block[:-tag - 1], SHORT, b"x")
        for n in range(1, 8):
            yield error(f"skip-head-{tag}-{n}", 0, block[:n], INIT, b"")

    # One-byte overrun, full destination followed by frame checks, and
    # both advertised windows around the native streaming limit.
    for n in (1, 255, 4095, 4096, 131071, 131072, 131073, 524289):
        raw = b"A" * n
        for window in (104, 105):
            wire = rle_frame(n, window)
            yield valid(f"window-{window}-{n}", raw, wire, validator=(True, raw) if window == 104 else (False, bytes(n)))
            for delta in (-1, 1):
                yield error(f"window-{window}-{n}-{delta}", n + delta, wire, WRONG, raw)

    # Ruzstd's frame API reports a checksum separately. This caller
    # accepts the actual bytes after native rejection. The independent
    # validator checks the hash in a separate experiment.
    raw = b"E" * 131073
    single = z.frame(raw)
    yield valid("sum-ok", raw, single, validator=(True, raw))
    for bit in range(32):
        broken = bytearray(single)
        broken[-4 + bit // 8] ^= 1 << (bit % 8)
        yield valid(f"single-{bit}", raw, bytes(broken), native_rejects=True, terminal=OK, validator=(False, raw))
        wire = x + skip(bit, bit % 16) + bytes(broken) + y
        yield valid(f"sum-{bit}", b"x" + raw + b"y", wire, native_rejects=True, terminal=OK)
    for cut in range(1, len(single)):
        yield error(f"cut-{cut}", len(raw) + 1, x + single[:cut], prefix=b"x")
    yield error("dictionary", 4, bytes.fromhex("28b52ffd21230421000061626364"), INIT)
    yield error("invalid-block", 1, bytes.fromhex("28b52ffd2001070000"), READ)
    for i, wire in enumerate((x[1:], b"\x00" * 11, b"\x50\x2a\x4d\x19" + bytes(32))):
        yield error(f"magic-{i}", 0, wire, INIT, b"")

    # A late truncated block after multiple full windows may leave a
    # prefix that has already reached the Vec. Keep all those bytes.
    stored = rng.randbytes((512 << 10) + 13)
    wire = ruzstd_cases.frame(stored)
    for cut in (1, 4, 5, 19, 131073):
        yield error(f"late-{cut}", len(stored), wire[:-cut], READ, stored[:256 << 10])

    # Change the vector inherited by the next read. Cross the 32-byte
    # stack probe and 8 KiB initial maximum with nonempty spare space.
    for n in (1, 7, 8, 9, 31, 32, 33, 63, 64, 65, 8191, 8192, 8193, 16386, 131072):
        start = b"p" * n
        leading = z.frame(start)
        good = start + raw
        yield valid(f"grow-{n}", good, leading + flip(single), native_rejects=True,
                    terminal=OK, validator=(False, good))
        yield error(f"partial-{n}", n + len(stored), leading + wire[:-1], READ,
                    available=start + stored, prefix=start)

    # The direct fallback requires at least four MiB and at most 8x.
    # Padding is a legal trailing skippable frame. Change only the ratio,
    # the expected size or the original frame's final checksum bit.
    for n in ((4 << 20) - 1, 4 << 20, (4 << 20) + 1):
        plain = b"F" * n
        first = z.frame(plain)
        for delta in (-1, 0, 1):
            space = (n + 7) // 8 + delta - len(first) - 8
            wire = flip(first) + skip(space)
            yield valid(f"gate-{n}-{delta}", plain, wire, native_rejects=True)
    n = 4 << 20
    plain = rng.randbytes(n)
    body = z.frame(plain)
    yield valid("direct-native", plain, body, validator=(True, plain))
    yield valid("direct-checksum", plain, flip(body), native_rejects=True, validator=(False, plain))
    yield valid("direct-second", plain + b"x", body + skip(44) + flip(x), native_rejects=True)
    yield error("direct-small", n, body + y, WRONG, plain + b"y")
    yield error("direct-large", n + 1, body, WRONG, plain)
    yield error("direct-unfinished", n, body[:-1], READ, plain[:1 << 20])
    yield error("direct-broken-skip", n, body + skip(19)[:-1], SHORT, plain)
    yield error("direct-junk", n, body + b"junk", INIT, plain)
