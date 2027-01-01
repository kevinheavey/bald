"""Independent checks of the real debug writer and its parallel output."""
from pathlib import Path
from random import Random
import struct
import subprocess
import tempfile
import zlib

from deflate_cases import exact
from shard_cases import Case, MARKER, MINIMUM, SHARD, encoded, sample

BLOCK = 31 * 1024 + 1


def stored_blocks(piece, final, raw):
    """Check BFINAL, LEN and NLEN separately, including empty blocks."""
    offset = pos = 0
    sizes = [BLOCK] * (len(raw) // BLOCK)
    tail = len(raw) % BLOCK
    if tail or final:
        sizes.append(tail)
    if not final:
        sizes.append(0)
    for i, size in enumerate(sizes):
        last, n, complement = struct.unpack_from("<BHH", piece, pos)
        if (last != int(final and i + 1 == len(sizes)) or n != size or n ^ complement != 0xffff
                or piece[pos+5:pos+5+n] != raw[offset:offset+n]):
            raise ValueError("wrong stored block, empty tail or sync flush")
        offset += n
        pos += 5 + n
    if pos != len(piece) or offset != len(raw):
        raise ValueError("unconsumed stored data")


def member(wire, raw, level):
    """Each shard must inflate starting with an empty dictionary."""
    flg = (1, 1, 94, 94, 94, 94, 156, 218, 218, 218)[level]
    if (wire[:2] != bytes([120, flg]) or int.from_bytes(wire[-4:], "big") != zlib.adler32(raw)
            or exact(wire, 15) != raw):
        raise ValueError("invalid level, member or combined trailer")
    payload = wire[2:-4]
    start = 0
    for offset in range(0, max(len(raw), 1), SHARD):
        expected = raw[offset:offset+SHARD]
        final = offset + SHARD >= len(raw)
        if final:
            end = len(payload)
            plain = exact(payload[start:], -15)
        else:
            # Marker bytes can also occur in the middle of a block. Consume
            # as many candidates as needed to reach the real output boundary.
            decoder = zlib.decompressobj(-15)
            end = start
            plain = bytearray()
            while True:
                marker = payload.find(MARKER, end)
                if marker < 0:
                    raise ValueError("missing full shard or sync flush")
                cursor = marker + len(MARKER)
                plain.extend(decoder.decompress(payload[end:marker]))
                before = len(plain)
                plain.extend(decoder.decompress(MARKER))
                if decoder.eof or decoder.unused_data or decoder.unconsumed_tail or len(plain) > SHARD:
                    raise ValueError("wrong nonfinal block or cursor")
                end = cursor
                # A true sync flush consumes the last four bytes without
                # producing output, even if the payload itself ends in them.
                if before == SHARD:
                    break
        if plain != expected:
            raise ValueError("shard is not independently decodable")
        if level == 0:
            stored_blocks(payload[start:end], final, expected)
        start = end


def more_levels(encoder, work, plain):
    previous = None
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        root = Path(tmp)
        (root / "plain.bin").write_bytes(plain)
        for workers in (1, 4):
            run = subprocess.run([encoder, str(workers), "levels"], cwd=root, capture_output=True,
                                 timeout=90, check=True)
            if run.stdout or run.stderr or (root / "plain.bin").read_bytes() != plain:
                raise ValueError("unexpected compressor I/O")
            current = {}
            for level in range(2, 10):
                path = root / f"level-{level}.bin"
                current[level] = path.read_bytes()
                path.unlink()
            if previous is not None and current != previous:
                raise ValueError("level output changed with thread count")
            previous = current
    return current


def encoding(name, codec, plain, wire, level, threads):
    return Case(name, 16, codec, len(plain), plain, wire, threads=threads,
                jobs="complete" if len(plain) > SHARD else "none", align=level, span=len(wire))


def inputs():
    for point in (BLOCK, 2 * BLOCK, 128 << 10, SHARD, SHARD + (128 << 10), 2 * SHARD):
        for size in range(point - 1, point + 2):
            yield f"bytes-{size}", sample(size)
    yield "empty", b""
    yield "one", b"!"
    yield "repeat", (b"debug_abbrev\x00.debug_line_str" * 21315)[:2 * SHARD + BLOCK]
    yield "marker", MARKER * 50 + Random(27).randbytes(SHARD + 609)
    yield "large", sample(MINIMUM + 9389)


def cases(encoder, work, frames):
    for label, plain in inputs():
        zlib1, stored, parts = encoded(encoder, work, plain, frames)
        members = {0: stored, 1: zlib1}
        if label in ("empty", "repeat", "marker", f"bytes-{SHARD}", f"bytes-{SHARD + 1}"):
            members.update(more_levels(encoder, work, plain))
        for level, wire in members.items():
            member(wire, plain, level)
        for n in ((1, 2, 4) if label == "large" else (1, 4) if len(plain) > SHARD else (4,)):
            for level, wire in members.items():
                yield encoding(f"zlib-{level}-{label}-{n}", 1, plain, wire, level, n)
            yield encoding(f"zstd-{label}-{n}", 2, plain, b"".join(parts), 0, n)
