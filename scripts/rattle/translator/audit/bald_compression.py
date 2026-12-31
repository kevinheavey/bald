"""Compare the linker's native section decoders using translated release dependencies."""
from collections import Counter
import ctypes as c
from hashlib import sha256
import itertools
import json
from pathlib import Path
import struct
import sys
import zlib

import native_compression as native
from verified import ROOT

LINKER = ROOT.parents[2] / "crates/bald-input-decompress/src/lib.rs"
FUNCTIONS = {
    "streaming_zstd": "35317b1e3fa5fd81bb2d1f39764f1547b698550f19cb7cdb2c705759790b96cc",
    "native_zstd": "826030f9f30778e3181e338edd72cfb91778b9d59648528cbdcfb21ba41520fd",
    "native_zlib": "e118d4700120d9162db4039df45abb9e815f391a10626a9c758fedc56d8e3c87",
}
INPUT = "8877f5acd5a47fe8e526c0db7e71ce4d4898616c39f92b7a0d984c9010196a0a"
HEADER = struct.Struct("<7I")
SIZES = (0, 1, 7, 63, 1023, 2048, 4095, 4096, 4097, 8192, 65535, 65536, 65537,
         131071, 131072, 131073, 262145, 819201)


def extract(body, name, digest):
    start = b"fn " + name.encode() + b"("
    if body.count(start) != 1:
        raise ValueError(f"missing or ambiguous {name}")
    offset = body.index(start)
    source = body[offset:body.index(b"\n}", offset) + 2]
    if sha256(source).hexdigest() != digest:
        raise ValueError(f"review changes to {name}")
    return source


def client():
    lib = LINKER.read_bytes()
    threshold = b"const FAST_ZLIB_MIN: usize = 4096;"
    if lib.splitlines().count(threshold) != 1:
        raise ValueError("changed native zlib threshold")
    return b"\n\n".join([Path(__file__).with_suffix(".rs").read_bytes(), threshold,
                          extract(native.CLIENT.read_bytes(), "input", INPUT),
                          *(extract(lib, name, digest) for name, digest in FUNCTIONS.items())])


def records(data):
    offset = 0
    for n, pattern in itertools.product(SIZES, range(3)):
        if offset + HEADER.size > len(data):
            raise ValueError("missing native decoder case")
        size, kind, single, multi, a, b, d = HEADER.unpack_from(data, offset)
        offset += HEADER.size
        if ((size, kind) != (n, pattern) or min(a, b, d) == 0 or max(a, b, d) >= 2 * n + 4096
                or offset + a + b + d > len(data)
                or single != (n >= 4096 and (n >= 131072 or n <= a * 8))
                or multi != (2 * n >= 4096 and (2 * n >= 131072 or 2 * n <= (2 * a + 11) * 8))):
            raise ValueError(f"wrong native decoder record {(n, pattern)}")
        yield (n, pattern, single, multi, data[offset:offset+a], data[offset+a:offset+a+b],
               data[offset+a+b:offset+a+b+d])
        offset += a + b + d
    if offset != len(data):
        raise ValueError("trailing native decoder output")


def validate(data):
    # Decode each frame independently of the statically linked Cargo archive.
    system = c.CDLL("libzstd.so.1")
    system.ZSTD_createDCtx.argtypes = ()
    system.ZSTD_createDCtx.restype = c.c_void_p
    system.ZSTD_freeDCtx.argtypes = (c.c_void_p,)
    system.ZSTD_freeDCtx.restype = c.c_size_t
    decode = system.ZSTD_decompress_usingDict
    decode.argtypes = (c.c_void_p, c.c_void_p, c.c_size_t, c.c_char_p, c.c_size_t, c.c_char_p, c.c_size_t)
    decode.restype = c.c_size_t
    frame_size = system.ZSTD_findFrameCompressedSize
    frame_size.argtypes = (c.c_char_p, c.c_size_t)
    frame_size.restype = c.c_size_t
    ctx = system.ZSTD_createDCtx()
    if not ctx:
        raise RuntimeError("cannot allocate decoder")
    summary = Counter()
    try:
        for n, pattern, single, multi, plain, packed, deflated in records(data):
            expected = native.original(n, pattern)
            for frame, dictionary in ((plain, b""), (packed, expected[:256])):
                out = c.create_string_buffer(max(n, 1))
                if (frame_size(frame, len(frame)) != len(frame)
                        or decode(ctx, out, n, frame, len(frame), dictionary, len(dictionary)) != n
                        or out.raw[:n] != expected):
                    raise ValueError(f"incorrect Zstd bytes for {(n, pattern, len(dictionary))}")
            decoder = zlib.decompressobj()
            if (decoder.decompress(deflated) + decoder.flush() != expected or not decoder.eof
                    or decoder.unused_data or decoder.unconsumed_tail):
                raise ValueError(f"incorrect zlib bytes for {(n, pattern)}")
            summary.update(inputs=1, independently_decoded=3, native_zlib=int(n >= 4096),
                           single_frame=single, multiple_frames=multi,
                           high_ratio=int(single and n > len(plain) * 8))
    finally:
        system.ZSTD_freeDCtx(ctx)
    if not all(summary[k] for k in ("native_zlib", "single_frame", "multiple_frames", "high_ratio")):
        raise ValueError("missing decoder coverage")
    return summary


def run(deflate, zstd):
    def capture():
        return native.inputs(deflate, "libdeflater"), native.inputs(zstd, "zstd_safe")

    report = native.compare(capture, client, validate)
    print(json.dumps(dict(report, linker_functions=FUNCTIONS, selected_upstream_tests="blocked (E0425)",
                          supplemental_feature="zdict_builder (compiler checks only)")))


if __name__ == "__main__":
    run(*(Path(arg).resolve(strict=True) for arg in sys.argv[1:]))
