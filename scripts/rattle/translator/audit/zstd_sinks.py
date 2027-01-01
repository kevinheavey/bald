"""Check the concrete byte-output API with the Cargo archive and an independent decoder."""
from collections import Counter
import ctypes as c
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
from struct import Struct
import subprocess
import sys
import tempfile

import native_compression as native
from measure import digest
from verified import WORKSPACE, tree_hash

INPUT = Struct("<IIIIi")
STATUS = Struct("<BQ")
DRIVER = Path(__file__).with_suffix(".rs")
PREFIX = b"\x5b\x2a\x4d\x18\x03\0\0\0abc"


class Independent:
    """libzstd.so.1 does not provide any of the client's codec symbols."""
    def __init__(self):
        self.z = c.CDLL("libzstd.so.1")
        size, ptr = c.c_size_t, c.c_void_p
        for name, result, args in [
                ("versionNumber", c.c_uint, []), ("compressBound", size, [size]),
                ("isError", c.c_uint, [size]), ("createCCtx", ptr, []), ("freeCCtx", size, [ptr]),
                ("CCtx_setParameter", size, [ptr, c.c_int, c.c_int]),
                ("compress2", size, [ptr, ptr, size, ptr, size]),
                ("decompress", size, [ptr, size, ptr, size])]:
            f = getattr(self.z, "ZSTD_" + name)
            f.restype, f.argtypes = result, args

    def frame(self, data):
        z = self.z
        ctx = z.ZSTD_createCCtx()
        if not ctx:
            raise ValueError("no encoding context")
        try:
            # ZSTD_c_checksumFlag, stable since 1.4.0. Check the flag in
            # the emitted frame as well as the setter's return code.
            cap = z.ZSTD_compressBound(len(data))
            out = c.create_string_buffer(cap)
            if z.ZSTD_isError(z.ZSTD_CCtx_setParameter(ctx, 201, 1)):
                raise ValueError("cannot enable content checksums")
            n = z.ZSTD_compress2(ctx, out, cap, data, len(data))
            if z.ZSTD_isError(n) or n < 9 or not out.raw[4] & 4:
                raise ValueError("expected a checksummed frame")
            return out.raw[:n]
        finally:
            z.ZSTD_freeCCtx(ctx)

    def decode(self, frame, size):
        out = c.create_string_buffer(max(1, size))
        n = self.z.ZSTD_decompress(out, size, frame, len(frame))
        if self.z.ZSTD_isError(n):
            return None
        if n > size:
            raise ValueError("independent decoder overrun")
        return out.raw[:n]


@dataclass(frozen=True)
class Case:
    category: str
    src: bytes
    capacity: int
    expected: bytes | None
    level: int | None = None

    def request(self, i):
        enc = int(self.level is not None)
        return INPUT.pack(enc, len(self.src), self.capacity, i % 32 + 1, self.level or 0) + self.src


def samples(lib):
    yield Case("no frames", b"", 0, b"")
    yield Case("skippable", PREFIX, 0, b"")
    for index, n in enumerate([0, 1, 7, 31, 32, 63, 257, 4095, 4096, 65535, 131071, 131072, 131073,
                               262143, 262144, 262145]):
        data = native.original(n, 1 + index % 2)
        coded = lib.frame(data)
        yield Case("exact", coded, n, data)
        yield Case("slack", coded, n + 31, data)
        yield Case("concatenated", coded + PREFIX + coded, n * 2, data + data)
        yield Case("second frame truncated", coded + PREFIX + coded[:-1], n * 2, None)
        yield Case("garbage", coded + b"\0", n + 1, None)
        if n:
            yield Case("short slice", coded, n - 1, None)
            yield Case("empty slice", coded, 0, None)
        for bit in range(32) if n <= 4096 else [0, 31]:
            wrong = bytearray(coded)
            wrong[-4 + bit // 8] ^= 1 << (bit % 8)
            yield Case("checksum", bytes(wrong), n, None)
        for cut in range(1, len(coded)) if n <= 63 else [1, 3, 5, len(coded) - 4, len(coded) - 1]:
            yield Case("cut", coded[:cut], n, None)
        for level in [-5, 0, 3, 9]:
            yield Case("encode", data, lib.z.ZSTD_compressBound(n), data, level)
            yield Case("short encode", data, index % 2, None, level)


def validate(lib, cases, payload):
    summary, codes, cursor = Counter(), Counter(), 0
    for i, case in enumerate(cases):
        end = cursor + STATUS.size
        prefix = i % 32 + 1
        start = end + prefix
        tail = start + case.capacity
        if tail + 33 > len(payload):
            raise ValueError(("incomplete reply", i))
        failed, value = STATUS.unpack_from(payload, cursor)
        if (payload[end:start] != b"\xa5" * prefix or payload[tail:tail + 33] != b"\xa5" * 33
                or failed != int(case.expected is None)):
            raise ValueError(("unexpected status or guard bytes", i, case.category, failed, value))
        cursor = tail + 33
        if failed:
            if not lib.z.ZSTD_isError(value):
                raise ValueError(("invalid error code", i, value))
            codes[str(value - (1 << 64))] += 1
        else:
            if value > case.capacity:
                raise ValueError(("invalid length", i, value))
            result = payload[start:start + value]
            if case.level is not None:
                result = lib.decode(result, len(case.src))
            if result != case.expected:
                raise ValueError(("output mismatch", i, case.category))
        summary[case.category] += 1
    if cursor != len(payload):
        raise ValueError("trailing reply")
    return dict(cases=len(cases), categories=summary, errors=codes, bytes=cursor, sha256=sha256(payload).hexdigest())


def run(report):
    baseline = native.inputs(report, "zstd_safe")
    original, staged, archive, info = baseline
    source = DRIVER.read_bytes()
    aliases = native.byte_sinks(staged["zstd_safe"].parent)
    edited = native.slice_calls(source.decode(), aliases, encode=True).encode()
    lib = Independent()
    cases = list(samples(lib))
    for case in cases:
        if case.level is None and lib.decode(case.src, case.capacity) != case.expected:
            raise ValueError(("bad independent fixture", case.category))
    data = b"".join(item.request(i) for i, item in enumerate(cases))
    with (tempfile.TemporaryDirectory() as tmp,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="zstd_outputs_") as folder):
        work, stage = Path(tmp), Path(folder)
        (work / "requests.bin").write_bytes(data)
        program, stamp = native.translated(stage, info["labels"].values(), edited)
        programs = dict(original=native.rust(work / "original", original, [archive], source),
                        staged=native.rust(work / "staged", staged, [archive], edited),
                        unproved=program)
        binaries = {key: digest(p) for key, p in programs.items()}
        first = None
        for _ in range(2):
            for key, p in programs.items():
                result = subprocess.run([p], cwd=work, timeout=180, check=True, capture_output=True)
                if result.stderr or (first is not None and first != result.stdout):
                    raise ValueError(("different complete byte output", key))
                if first is None:
                    first = result.stdout
                    summary = validate(lib, cases, first)
        if (stamp != tree_hash(stage) or data != (work / "requests.bin").read_bytes()
                or any(digest(p) != binaries[key] for key, p in programs.items())
                or DRIVER.read_bytes() != source or native.inputs(report, "zstd_safe") != baseline):
            raise ValueError("output client inputs changed")
    print(json.dumps(dict(summary, binaries=binaries, reference_version=lib.z.ZSTD_versionNumber(),
                          linked=info["archive"], request_sha256=sha256(data).hexdigest(),
                          repetitions=2, unproved=True), sort_keys=True))


if __name__ == "__main__":
    run(Path(sys.argv[1]).resolve(strict=True))
