"""Validate and replay the calls of one zlib-rs test process at a time."""
from collections import Counter
from pathlib import Path
import re
import signal
from struct import iter_unpack, pack, unpack_from
import subprocess
import tempfile
import zlib

from verified import tree_hash
import zlib_cargo as cargo

WORDS = "deflate::slide_hash::tests::slide_is_rust_slide"
COMBINE = {"adler32::test::test_adler32_combine", "crc32::combine::test::test_crc32_combine"}
PROPERTIES = {
    "crc32::test::crc_fold_is_crc32fast",
    *("crc32::braid::test::" + name + "_is_crc32fast" for name in ("naive", "words", "braid_4", "braid_5", "braid_6")),
}
REFERENCES = {
    "crc32::test::test_crc32_fold": 1,
    "crc32::test::test_crc32_fold_align": 32,
    "crc32::braid::test::words_endianness": 1,
    "crc32::braid::test::crc32_naive_inner_endianness_and_alignment": 8,
}


def choices(config):
    if len(config) != 100 * 20:
        raise ValueError("wrong sample count")
    result = bytearray()
    windows = [*range(9, 16), *range(25, 32), *range(-15, -8)]
    for level, method, window, mem, strategy in iter_unpack("<iiiii", config):
        if method != 8:
            raise ValueError("unexpected method")
        for value, domain in [(level, range(10)), (window, windows), (mem, range(1, 10)), (strategy, range(5))]:
            result.extend([len(domain), domain.index(value)])
    return bytes(result)


def records(raw, crc):
    data = []
    i = 0
    while i < len(raw):
        if i + 8 > len(raw):
            raise ValueError("truncated development call")
        n, arg = unpack_from("<II", raw, i)
        start = i + 8
        i = start + n
        payload = raw[start:i]
        if len(payload) != n:
            raise ValueError("short development payload")
        if crc:
            if raw[i:i+4] != pack("<I", zlib.crc32(payload, arg)):
                raise ValueError("crc32fast reference disagreement")
            i += 4
        data.append((arg, payload))
    return data


def folds():
    # Require independent results over the exact bytes sent to the
    # fold and fold-copy entry points. Nonzero seeds need 64 bytes.
    data = bytes((97 * i + 117) % 256 for i in range(4096))
    expected = bytearray()
    for start in range(16):
        for n in (0, 1, 15, 16, 17, 30, 31, 32, 33, 47, 48, 49, 62, 63, 64, 65, 95, 96, 127, 128, 1024):
            for arg in (0, 0, 1, 0xffffffff):
                if arg == 0 or n >= 64:
                    expected.extend(pack("<I", zlib.crc32(data[start:start+n], arg)))
    return bytes(expected)


def data(name, trace, stats):
    raw = {p.name: p.read_bytes() for p in trace.iterdir()}
    inputs, outputs = {}, {}
    properties = []
    if name in COMBINE or name in PROPERTIES or name == WORDS:
        inputs["arguments.bin"] = raw.pop("arguments.bin")
        properties = records(inputs["arguments.bin"], False)
        if (len(properties) != 100 or (name in COMBINE and any(arg for arg, _ in properties))
                or (name == WORDS and any(len(b) % 2 or arg > 65535 for arg, b in properties))):
            raise ValueError(("unexpected QuickCheck calls", name))
        stats["properties"] += len(properties)
        outputs["replayed.bin"] = pack("<I", len(properties))
    if name in PROPERTIES or name in REFERENCES:
        inputs["crc.bin"] = raw.pop("crc.bin")
        calls = records(inputs["crc.bin"], True)
        if len(calls) != REFERENCES.get(name, 100) or (properties and properties != calls):
            raise ValueError(("unexpected crc32fast calls", name))
        outputs["checked.bin"] = pack("<Q", len(inputs["crc.bin"]))
        stats["crc32fast"] += len(calls)
    if name == cargo.VALID:
        outputs["fold.bin"] = raw.pop("fold.bin")
        if outputs["fold.bin"] != folds():
            raise ValueError("Rust PCLMUL folding disagrees with independent CRC")
        stats["folds"] += len(outputs["fold.bin"]) // 4
    if name == cargo.CONFIG:
        outputs["config.bin"] = raw.pop("config.bin")
        inputs["choices.bin"] = choices(outputs["config.bin"])
        stats["configurations"] += 100
    if raw:
        raise ValueError(("unreviewed files", name, raw.keys()))
    return inputs, outputs


def tests(text):
    mapping = {}
    panics = []
    for row in text.splitlines():
        match = re.fullmatch(r"([a-f0-9]{1,16}) zlib_rs::([\w:]+)( panics )?", row)
        if not match or match[2] in mapping or match[1] in mapping.values():
            raise ValueError(("unexpected Rattle test", row))
        mapping[match[2]] = match[1]
        if match[3]:
            panics.append(match[2])
    cargo.names(list(mapping), panics, True)
    return mapping


def execute(exe, ident, inputs, outputs, name):
    with tempfile.TemporaryDirectory() as d:
        root = Path(d)
        for filename, body in inputs.items():
            (root / filename).write_bytes(body)
        run = subprocess.run([exe, ident], cwd=root, env=cargo.ENV, capture_output=True, timeout=30)
        files = {p.name: p.read_bytes() for p in root.iterdir()}
        expected = cargo.DIAGNOSTIC.encode() if name == cargo.REUSE else b""
        good = run.returncode == 50 and run.stderr == expected
        if name in cargo.TRAPS:
            _, message = cargo.TRAPS[name]
            expected = rb"panicked at [^/]+/zlib_rs/src/crc32/pclmulqdq\.rs:\d+:\d+:\n"
            good = run.returncode == -signal.SIGILL and re.fullmatch(
                expected + re.escape(message.encode()) + rb"\n", run.stderr)
        if not good or run.stdout or files != inputs | outputs:
            raise ValueError((name, run.returncode, run.stdout[:150], run.stderr[:400], files.keys()))


def exercise(exe, trace, expected):
    stamp = tree_hash(trace)
    methods = tests(exe.with_name("zlib_rs.tests.test-list").read_text())
    if expected != sorted(methods) or sorted(p.name for p in trace.iterdir()) != expected:
        raise ValueError("Rust and stock Rattle test lists differ")
    stats = Counter()
    for name in expected:
        inputs, outputs = data(name, trace / name, stats)
        for _ in range(2):
            execute(exe, methods[name], inputs, outputs, name)
    if stats != dict(properties=900, crc32fast=642, configurations=100, folds=896) or tree_hash(trace) != stamp:
        raise ValueError(("wrong test coverage", stats))
    print("Rattle matched 86 upstream tests and four additional checks twice", dict(stats), flush=True)
