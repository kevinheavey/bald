"""Bald cache records, complete shard streams and single-edit replays."""
from dataclasses import dataclass, replace
from random import Random
from struct import pack, unpack_from
import zlib

import codec_cache_cases as cache
from shard_cases import SHARD, MARKER
import shard_encoding


ZSTD = 255


def packed(source, encoded):
    """Locate the first needle in each allowed search window. Compare
    the whole candidate, then serialize the list of maximal spans.
    """
    if len(source) < 4096 or len(encoded) < len(source) * 9 // 10:
        return b""
    spans = []
    shift = 0
    failed = False
    for pos in range(0, len(source), 1024):
        chunk = source[pos:pos+1024]
        prefix = chunk[:16]
        start = shift + pos
        at = encoded.find(prefix, start, start + len(prefix) + 64)
        if at < 0 or not encoded.startswith(chunk, at):
            if failed:
                return b""
            failed = True
            continue
        failed = False
        shift = at - pos
        if spans:
            previous, offset, count = spans[-1]
            if previous + count == at and offset + count == pos:
                spans[-1] = (previous, offset, count + len(chunk))
                continue
        spans.append((at, pos, len(chunk)))
    end = 0
    data = bytearray()
    for at, pos, count in spans:
        if end < at:
            data.extend(cache.literal(encoded[end:at]))
        data.extend(cache.ref(pos, count))
        end = at + count
    if end < len(encoded):
        data.extend(cache.literal(encoded[end:]))
    wire = cache.record(len(encoded), bytes(data))
    return wire if len(wire) < len(encoded) else b""


def synthetic():
    rng = Random(8601)
    for size in (0, 1, 4095, 4096, 4097, 4111, 4112, 5119, 5120, 8192, 31745, SHARD):
        src = rng.randbytes(size)
        for prefix in (0, 1, 15, 16, 63, 64, 65):
            yield src, rng.randbytes(prefix) + src + b"\xff"
        for n in (size*9//10 - 1, size*9//10):
            yield src, src[:max(0, n)]
        yield src, bytes(size)
        if size >= 4096:
            # The window may contain a second complete match. The
            # compressor only checks the *first* occurrence of a needle.
            yield src, src[:16] + b"x" + src
            for changes in ((0,), (0, 1024), (1024, 3072), (size-1,)):
                data = bytearray(src)
                for at in changes:
                    data[at] ^= 1
                yield src, bytes(data)
    # A valid but unhelpful combination of literals and references.
    yield b"\0" * 4097, b"\1"*2048 + b"\0"*2049


def field(data):
    return pack("<I", len(data)) + data


def take(result, pos):
    n, = unpack_from("<I", result, pos)
    at = pos + 4
    if at + n > len(result):
        raise ValueError("truncated compressed cache reply")
    return result[at:at+n], at + n


@dataclass(frozen=True)
class Job:
    name: str
    source: bytes
    level: int
    threads: int = 4
    rows: tuple = ()

    def request(self):
        def key(i):
            if isinstance(i, int):
                return pack("<I", i)
            if len(i) != 16:
                raise ValueError("bad retained key length")
            return pack("<I", cache.WORD) + i

        return (bytes([self.level, self.threads]) + field(self.source) + pack("<I", len(self.rows)) +
                b"".join(key(i) + field(data) for i, data in self.rows))

    @property
    def pieces(self):
        return [self.source[i:i+SHARD] for i in range(0, len(self.source), SHARD)]

    @property
    def minimum(self):
        return 1 if self.level == ZSTD else 5


@dataclass(frozen=True)
class Result:
    stream: bytes
    ids: tuple
    records: tuple

    @classmethod
    def parse(cls, job, data, pos):
        stream, pos = take(data, pos)
        keys = []
        records = []
        for _ in range(len(job.pieces)*2):
            keys.append(data[pos:pos+16])
            value, pos = take(data, pos+16)
            records.append(value)
        return cls(stream, tuple(keys), tuple(records)), pos

    def verify(self, job, frames):
        """Check every retained checksum and the order of the final stream."""
        units = []
        if job.level == ZSTD:
            parts = frames.split(self.stream, job.source)
        else:
            shard_encoding.member(self.stream, job.source, job.level)
        for i, src in enumerate(job.pieces):
            direct, ref = self.records[2*i:2*i+2]
            if bool(direct) == bool(ref):
                raise ValueError((job.name, i, "expected exactly one published key"))
            if ref:
                receipt = cache.decode(src, ref, job.minimum)
                if receipt.code != cache.OK:
                    raise ValueError((job.name, i, "bad published record"))
                unit = receipt.made
            else:
                unit = direct
            if not job.minimum <= len(unit) <= 2*len(src) + 4096:
                raise ValueError("wrong cache piece size")
            if job.level == ZSTD:
                if unit != parts[i]:
                    raise ValueError("cache differs from Zstd frame")
            elif unpack_from("<I", unit)[0] != zlib.adler32(src):
                raise ValueError("wrong cached shard checksum")
            if ref != packed(src, unit):
                raise ValueError((job.name, i, "wrong storage choice or reference bytes"))
            units.append(unit)
        if job.level != ZSTD and b"".join(piece[4:] for piece in units) != self.stream[2:-4]:
            raise ValueError("raw cache pieces differ from DEFLATE stream")
        return units


def jobs():
    rng = Random(109)
    for size in (8192, 31745, 65535, (128 << 10)-1, 128 << 10, (128 << 10)+1, SHARD-1, SHARD, SHARD+1):
        data = rng.randbytes(size)
        for level in (0, 1, ZSTD):
            yield Job(f"edge-{level}-{size}", data, level)
    for level in range(10):
        yield Job(f"level-{level}", (b"DW_FORM_string\0" * 22000) + MARKER, level)
    # Duplicated shards have the same Zstd key. Only the last zlib
    # shard of a stream uses its finish bit, independent of its bytes.
    same = rng.randbytes(SHARD)
    dense = b"abcd"*(SHARD//4)
    for level in (0, 1, 6, ZSTD):
        yield Job(f"duplicate-{level}", same*3, level)
        yield Job(f"mixed-{level}", same + dense + rng.randbytes(SHARD) + dense[:19001], level)
    for level in (0, 1, ZSTD):
        yield Job(f"parallel-{level}", rng.randbytes(16*SHARD+7), level)


def retries(job, result):
    rows = {}
    seen = set()
    for i, (key, data) in enumerate(zip(result.ids, result.records, strict=True)):
        if data and key not in seen:
            rows[i] = data
            seen.add(key)

    def variant(name, previous):
        return replace(job, name=job.name + "-" + name, rows=tuple(previous.items()))

    yield variant("warm", rows)
    if job.name.startswith("mixed"):
        for i, (index, data) in enumerate(rows.items()):
            yield variant(f"miss-{i}", {k: v for k, v in rows.items() if k != index})
            if index & 1:
                # Keep a real reference under a too-short or too-long
                # direct entry. A zlib piece has a four-byte sum prefix.
                if job.minimum > 1:
                    yield variant(f"short-{i}", {**rows, index-1: bytes(job.minimum-1)})
                yield variant(f"huge-{i}", {**rows, index-1: bytes(2*len(job.pieces[index//2])+4097)})
                for fault, bad in enumerate((data[:4], data[:-1], b"\2" + data[1:], data + b"\0",
                                             cache.record(job.minimum-1, b""),
                                             cache.record(job.minimum, cache.ref(cache.WORD, job.minimum)))):
                    yield variant(f"bad-{i}-{fault}", {**rows, index: bad})
            else:
                yield variant(f"huge-{i}", {**rows, index: bytes(2*len(job.pieces[index//2])+4097)})
                if job.minimum > 1:
                    yield variant(f"short-{i}", {**rows, index: bytes(job.minimum-1)})


def edited(job, result):
    # Insert records under their *previous* keys, including the records
    # which no longer apply. The real store should discard every stale key.
    rows = tuple({k: v for k, v in zip(result.ids, result.records, strict=True) if v}.items())
    for i in (0, SHARD-1, SHARD, 2*SHARD+17, len(job.source)-1):
        data = bytearray(job.source)
        data[i] ^= 1
        yield replace(job, name=f"{job.name}-edit-{i}", source=bytes(data), rows=rows)
    yield replace(job, name=f"{job.name}-shrink", source=job.source[:3*SHARD], rows=rows)
    yield replace(job, name=f"{job.name}-extend", source=job.source + bytes(SHARD), rows=rows)
    if job.level != ZSTD:
        yield replace(job, name=f"{job.name}-level", level=job.level+1, rows=rows)


def trusted(job, result, units):
    """Authenticated records carry no additional in-cache codec test.
    Exercise both choices using payloads which are structurally valid
    and no longer decode with their original content checksum.
    """
    index = next(i for i in range(len(units)) if len(units[i]) >= job.minimum)
    src = job.pieces[index]
    rows = dict(next(retries(job, result)).rows)
    original = units[index]
    data = bytearray(original)
    data[-1 if job.level == ZSTD else 0] ^= 1
    damaged = bytes(data)
    if 2*index + 1 in rows:
        # Even the original input reference will lose to a direct hit.
        yield replace(job, name=job.name + "-priority", rows=tuple({**rows, 2*index: damaged}.items())), 2*index, damaged
    literal = cache.record(len(damaged), cache.literal(damaged))
    if len(literal)-1 <= 2*len(src)+4096:
        rows.pop(2*index, None)
        rows[2*index+1] = literal
        yield replace(job, name=job.name + "-literal", rows=tuple(rows.items())), 2*index+1, literal
