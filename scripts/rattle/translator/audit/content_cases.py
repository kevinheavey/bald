"""Independent 64-bit, prefix, layout and real Zstd trailer checks."""
import ctypes as c
from random import Random
from struct import pack, unpack_from

from ruzstd_inputs import checked


def samples():
    rng = Random(501021)
    for n in range(162):
        data = rng.randbytes(n)
        # Cover all buffer offsets, including writes straddling a stripe,
        # an empty write with residual bytes and an empty final suffix.
        for i in sorted(set([0, n, n // 2, *range(min(33, n + 1))])):
            seed = rng.choice((0, 1, (1 << 64) - 1, rng.getrandbits(64)))
            yield seed, data, i, 1 + (i + n) % 39, (i + n) % 32
    for n in (31, 32, 33, 256, 1024, 4097, 16384, 65537, 262144, 262177):
        for alignment in range(32):
            data = rng.randbytes(n)
            yield rng.getrandbits(64), data, n // 2, rng.choice((1, 8, 31, 32, 33, 1009)), alignment
    for n in (5552, 131072, 262144, 4194311):
        for value in (0, 255):
            yield 0, bytes([value]) * n, 31, 128 << 10, value & 31


def exercise():
    lib = c.CDLL("libxxhash.so.0")
    lib.XXH64.argtypes = (c.c_char_p, c.c_size_t, c.c_uint64)
    lib.XXH64.restype = c.c_uint64
    answers = []
    requests = bytearray()

    def add(seed, data, split, stride, align):
        n = len(data)
        requests.extend(pack("<Q4I", seed, n, split, stride, align))
        requests.extend(data)
        expected = lib.XXH64(data, n, seed)
        answers.append((n, lib.XXH64(data, split, seed), expected))
        return expected

    for sample in samples():
        add(*sample)
    frames = sorted((checked() / "decodecorpus_files").glob("*.zst"))
    if len(frames) != 101:
        raise ValueError("missing Zstd corpus")
    for i, path in enumerate(frames):
        wire = path.read_bytes()
        data = path.with_suffix("").read_bytes()
        expected = add(0, data, min(17, len(data)), 131072, i % 32)
        if not wire[4] & 4 or int.from_bytes(wire[-4:], "little") != expected & 0xffff_ffff:
            raise ValueError(("wrong stored frame checksum", path.name))
    return bytes(requests), answers


def validate(data, answers):
    if len(data) < 16:
        raise ValueError("missing XXH64 layout")
    if unpack_from("<QQ", data) != (88, 8):
        raise ValueError(("XXH64 size or alignment", unpack_from("<QQ", data)))
    pos = 16
    for i, (length, prefix, expected) in enumerate(answers):
        if len(data) - pos < 16 + (4 if length <= 96 else 0):
            raise ValueError(("truncated XXH64 result", i))
        found = unpack_from("<QQ", data, pos)
        if found != (prefix, expected):
            raise ValueError(("wrong XXH64 value", i, found, (prefix, expected)))
        pos += 16
        if length <= 96:
            n, = unpack_from("<I", data, pos)
            pos += 4
            if not 0 < n <= len(data) - pos or not data[pos:pos+n].startswith(b"Hasher { seed: "):
                raise ValueError(("wrong debug form", i, data[pos:pos+60]))
            pos += n
    if pos != len(data):
        raise ValueError(("wrong answer length", pos, len(data)))
