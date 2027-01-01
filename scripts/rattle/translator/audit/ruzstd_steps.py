"""Independent plaintext and cursor model for resumable Zstd decoding."""
from collections import Counter
import ctypes as c
from random import Random
from struct import calcsize, pack, unpack_from

import content_frames
import dwarf_cases
from ruzstd_cases import SHARD, frame
from shard_cases import Frames

STATE = "<B4QBIBI"
STEP = "<QQB4QBIBI"


class Buffer(c.Structure):
    _fields_ = (("data", c.c_void_p), ("size", c.c_size_t), ("pos", c.c_size_t))


class Oracle(Frames):
    """Use independent streaming libzstd for decoded block sizes and libxxhash for prefixes."""

    def __init__(self):
        super().__init__()
        self.xxh = c.CDLL("libxxhash.so.0").XXH64
        self.xxh.argtypes = c.c_char_p, c.c_size_t, c.c_uint64
        self.xxh.restype = c.c_uint64
        for name, result, args in [
            ("ZSTD_createDStream", c.c_void_p, []),
            ("ZSTD_freeDStream", c.c_size_t, [c.c_void_p]),
            ("ZSTD_initDStream", c.c_size_t, [c.c_void_p]),
            ("ZSTD_decompressStream", c.c_size_t, [c.c_void_p, c.POINTER(Buffer), c.POINTER(Buffer)]),
            ("ZSTD_isError", c.c_uint, [c.c_size_t]),
        ]:
            op = getattr(self.lib, name)
            op.restype = result
            op.argtypes = args

    def checksum(self, plain, n):
        if not 0 <= n <= len(plain):
            raise ValueError("prefix outside the frame")
        return self.xxh(plain, n, 0) & 0xffff_ffff

    def blocks(self, wire, plain, stats):
        if (wire[:6] not in (SHARD, SHARD[:-1] + b"\0") or not self.matches(wire, plain)
                or wire[-4:] != pack("<I", self.checksum(plain, len(plain)))):
            raise ValueError("bad Zstd stream oracle input")
        ctx = self.lib.ZSTD_createDStream()
        if not ctx:
            raise ValueError("no system decoder")
        encoded = c.create_string_buffer(wire)
        decoded = c.create_string_buffer(len(plain) + 1)
        src = Buffer(c.addressof(encoded), 6, 0)
        dst = Buffer(c.addressof(decoded), len(decoded), 0)

        def through(end):
            src.size = end
            expected = self.lib.ZSTD_decompressStream(ctx, c.byref(dst), c.byref(src))
            if (self.lib.ZSTD_isError(expected) or src.pos != end or (expected == 0) != (end == len(wire))):
                raise ValueError(("bad independent block cursor", end, src.pos, expected))
            return dst.pos

        result = []
        try:
            if self.lib.ZSTD_isError(self.lib.ZSTD_initDStream(ctx)):
                raise ValueError("could not start streaming decoder")
            pos = 6
            while True:
                tag = int.from_bytes(wire[pos:pos + 3], "little")
                kind = (tag >> 1) & 3
                if kind == 3:
                    raise ValueError("reserved Zstd block type")
                stats[("raw", "rle", "compressed")[kind]] += 1
                pos += 3 + (1 if kind == 1 else tag >> 3)
                if pos + 4 > len(wire):
                    raise ValueError("mis-sized block")
                result.append((pos, through(pos)))
                if tag & 1:
                    break
            if (pos != len(wire) - 4 or result[-1][1] != len(plain) or through(len(wire)) != len(plain)
                    or decoded.raw[:-1] != plain):
                raise ValueError("different independent frame output")
        finally:
            if self.lib.ZSTD_freeDStream(ctx):
                raise ValueError("could not close streaming decoder")
        return result


def session(oracle, wire, plain, blocks, mode, stats):
    if mode not in ("joined", "held", "split", "flipped"):
        raise ValueError("unknown retry schedule")
    requests, expected = bytearray(), bytearray()
    count = pos = consumed_blocks = delivered = decoded = 0
    end = len(wire)
    window = 1 << (10 + (wire[5] >> 3))
    seen = None
    corrupt = mode == "flipped"
    if corrupt:
        wire = wire[:-1] + bytes([wire[-1] ^ 128])
        stats["flipped"] += 1
    wire += SHARD + b"\x07"  # trailing bytes are not part of this frame

    def call(stop, capacity):
        nonlocal count, pos, consumed_blocks, delivered, decoded, seen
        if not pos <= stop <= len(wire):
            raise ValueError(("bad schedule", pos, stop))
        start = pos
        chunk = wire[pos:stop]
        requests.extend(pack("<II", len(chunk), capacity) + chunk)
        if not pos:
            if stop < 6:
                raise ValueError("initial header required")
            pos = 6
        retry = consumed_blocks == len(blocks) and seen is None
        while consumed_blocks < len(blocks) and blocks[consumed_blocks][0] <= stop:
            pos, decoded = blocks[consumed_blocks]
            consumed_blocks += 1
        last = consumed_blocks == len(blocks)
        if last and stop >= end:
            pos = end
            seen = int.from_bytes(wire[pos - 4:pos], "little")
        # 0.8.3 reports 4 even on a retry offering only 0..3 bytes,
        # and the early return bypasses the drain on all such retries.
        reported = 4 if retry else pos - start
        if reported > len(chunk):
            stats["overreported"] += 1
        if retry:
            stats["trailer_only"] += 1
        ready = decoded - delivered
        written = 0 if retry else min(capacity, ready if last else max(0, ready - window))
        before = delivered
        delivered += written
        # read() uses frame_finished. can_collect() also needs the checksum.
        available = decoded - delivered
        if seen is None:
            available = max(0, available - window)
        expected.extend(pack(STEP, reported, written, seen is not None, pos, consumed_blocks, available,
                             0, seen is not None, seen or 0, 1, oracle.checksum(plain, delivered)))
        expected.extend(plain[before:delivered])
        count += 1
        stats["calls"] += 1
        stats["zero_capacity"] += capacity == 0
        stats["empty_input"] += not chunk
        stats["pre_trailer_output"] += bool(written and last and seen is None)
        stats["window_drains"] += bool(written and not last)
        stats["no_progress"] += delivered == before and pos == start

    if mode == "joined":
        call(len(wire), 1)
    elif mode == "held":
        call(end - 4, 0)
        call(end, 131072)
    else:
        call(6, 0)
        for number, (boundary, _) in enumerate(blocks):
            for added in (0, 1, 2):
                call(pos + added, added)
            if boundary > pos + 3:
                call(boundary - 1, 31)
            call(boundary, (65537, 262144, 17, 131071)[number % 4])
        for k in range(5):
            call(end - 4 + k, 131072)
    for n in (0, 1, 31, 32, 262144, len(plain) + 1):
        call(end, n)
    if pos != end or seen is None or delivered != len(plain) or corrupt == (seen == oracle.checksum(plain, delivered)):
        raise ValueError("incomplete test schedule")
    stats["sessions"] += 1
    return pack("<BII", 6, count, len(requests)) + requests, bytes(expected)


def schedules():
    rng = Random(184272)
    stats = Counter()
    oracle = Oracle()
    req, result = bytearray(), bytearray()
    sizes = [0, 1, 2, 3, 15, 16, 17, 31, 32, 33, 255, 256, 257, 4097, 131071, 131072, 131073,
             262143, 262144, 262145, 524305, 1048579]
    for size in sizes:
        mixed = (rng.randbytes(8057) + bytes(8888)) * (1 + size // 16945)
        for plain in (rng.randbytes(size), b"a" * size, mixed[:size]):
            wire = frame(plain)
            blocks = oracle.blocks(wire, plain, stats)
            for mode in ("joined", "held", "split", "flipped"):
                request, expected = session(oracle, wire, plain, blocks, mode, stats)
                req.extend(request)
                result.extend(expected)
    return bytes(req), bytes(result), stats


def validate_requests():
    frames = Frames()
    for cases in [dwarf_cases.streams(frames), dwarf_cases.upstream_cases(frames), content_frames.trailers()]:
        for case in cases:
            if case.codec != 2:
                continue
            msg, ok, size = unpack_from("<BQI", case.expected)
            wire = case.args[4:]
            plain = case.expected[13:]
            if (case.op != 3 or msg or ok not in (0, 1) or case.args[:4] != pack("<I", len(wire))
                    or len(plain) != ok * size or case.remainder != (1 - ok) * size):
                raise ValueError(("changed decoded frame fixture", case.name))
            yield case.name, 7, size, wire, plain if ok else None


def whole_frames():
    # decode_all and Bald's validator apply different policies, even
    # on exactly the same input and destination length.
    rng = Random(221375)
    skip = bytes.fromhex("502a4d1803000000") + b"xyz"
    for length in (0, 1, 2, 16, 255, 1024, 8193, 262144, 262145):
        for plain in (rng.randbytes(length), b"k" * length):
            wire = frame(plain)
            flipped = wire[:-1] + bytes([wire[-1] ^ 1])
            for name, data, limit, expected in [
                ("whole", wire, length, plain),
                ("wide", wire, length + 7, plain),
                ("corrupt", flipped, length, plain),
                ("second_corrupt", wire + flipped, 2 * length, plain * 2),
                ("first_corrupt", flipped + wire, 2 * length, plain * 2),
                ("skip", skip + wire + skip + flipped + skip, 2 * length, plain * 2),
                ("skip_length", wire + skip[:-1], length, None),
                ("trailing", wire + b"!", length, None),
                ("reserved", wire[:6] + b"\x07\0\0" + wire[9:], length, None),
                ("magic", b"_" + wire[1:], length, None),
                ("missing_dict", SHARD[:4] + b"\x05\x38\x03" + wire[6:], length, None),
            ]:
                yield name, 8, limit, data, expected
            if length:
                yield "small", 8, length - 1, wire, None
                yield "last_small", 8, 2 * length - 1, wire * 2, None
            for stop in sorted(set([*range(1, 10), *(len(wire) - k for k in range(1, 7))])):
                yield "cut", 8, length, wire[:stop], None
    yield "empty", 8, 0, b"", b""
    yield "skipped", 8, 1, skip, b""


def complete_requests(items):
    return b"".join(pack("<BII", op, size, len(wire)) + wire for _, op, size, wire, _ in items)


def inspect_complete(items, answers):
    pos = 0
    stats = Counter()
    for name, op, size, wire, expected in items:
        if op == 7:
            status, = unpack_from("<B", answers, pos)
            if status != int(expected is not None):
                raise ValueError((name, "validator decision", status, size, len(wire)))
            pos += 1
        else:
            status, n = unpack_from("<BI", answers, pos)
            note = answers[pos + 5:pos + 5 + n]
            pos += 5 + n
            if (status != int(expected is None) or not note
                    or (not status and note != pack("<Q", len(expected)))):
                raise ValueError((name, "frame observation", size, len(wire), status, note))
            if status:
                stats["error." + note.decode()] += 1
            done, used, blocks, left, _, have, stored, active, calculated = unpack_from(STATE, answers, pos)
            pos += calcsize(STATE)
            if expected is not None and name not in ("empty", "skipped"):
                if not done or not blocks or not used or left or not have or not active:
                    raise ValueError((name, "incomplete frame"))
                if (stored != calculated) != (name in ("corrupt", "second_corrupt", "skip")):
                    raise ValueError((name, "unexpected trailer state", stored, calculated))
                stats["mismatched_sum"] += stored != calculated
        storage = answers[pos:pos + size + 2]
        pos += size + 2
        if len(storage) != size + 2 or storage[0] != 167 or storage[-1] != 167:
            raise ValueError((name, "frame guards"))
        if expected is not None and storage[1:-1] != expected + b"\xa7" * (size - len(expected)):
            raise ValueError((name, "frame contents"))
        stats["rejected" if expected is None else "accepted"] += 1
    if pos != len(answers):
        raise ValueError("extra Zstd frame responses")
    return stats
