"""Time the release zlib-rs path without the libdeflate shortcut."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import tempfile
import zlib

import measure
import miniz_trace
from ruzstd_bench import corpus
from shard_cases import Case, Frames, SHARD, encoded, flip
import shard_release
import shards
from verified import WORKSPACE, tree_hash
import zlib_release as release
import zlib_stream


def source():
    fast = b"fn fast_zlib_member("
    return Path(__file__).with_suffix(".rs").read_bytes() + b"\n" + fast + zlib_stream.source().split(fast)[1]


def cases(data, member, stored):
    def one(name, op, plain, wire, suffix=b""):
        used, made = (0, 0) if op == 3 else (len(wire), len(plain))
        return Case(name, op, 1, len(plain), wire + suffix, plain, first=used, second=made, threads=1)

    yield one("dwarf-hot", 0, data[:16384], zlib.compress(data[:16384], 6)), 255
    yield one("dwarf-piece", 0, data[:SHARD], zlib.compress(data[:SHARD], 6)), 128
    final = zlib.compress(data, 6)
    yield one("dwarf-suffix", 0, data, final, zlib.compress(b"next member")), 32
    yield one("dwarf-resume", 1, data, final), 32
    yield one("dwarf-adler", 2, data, flip(final)), 32
    yield one("dwarf-fast-failure", 3, data, flip(final)), 32
    yield one("bald-sync", 0, data, member), 32
    yield one("bald-stored", 0, data, stored), 128
    repeated = b"x" * ((4 << 20) + 13)
    yield one("long-matches", 0, repeated, zlib.compress(repeated, 9)), 32


def trace(work, gdb, app, case):
    targets = {
        "inflate": ("zlib_rs::stable::impl-Inflate::decompress_uninit", []),
        "fast": ("zlib_rs::inflate::inflate_fast_help_avx2", []),
        "vanilla": ("zlib_rs::inflate::inflate_fast_help_vanilla", []),
        "packed": ("zlib_rs::adler32::avx2::adler32_avx2", []),
    }
    hits, _ = miniz_trace.observe(work, app, gdb, case.request(1), targets, pool_case=case)
    count = Counter(hits)
    if (count["inflate"] != 1 + (case.op == 1) or count["vanilla"] or not count["packed"]
            or not count["fast"] and case.name != "bald-stored"):
        raise ValueError((case.name, "review AVX2 paths", count))
    print(case.name, "one iteration", dict(count), flush=True)


def exercise(work, programs, encoder, gdb):
    data = corpus(work)
    member, stored, _ = encoded(encoder, work, data, Frames())
    monitor = measure.monitor(work)
    for case, rounds in cases(data, member, stored):
        if gdb:
            trace(work, gdb, programs["rattle_unproved"], case)
        shards.time_case(work, monitor, programs, case, iterations=rounds, repeats=6)


def run(report, gdb):
    label, control = release.inputs(report)
    required = shard_release.selected(report)
    code = source()
    with (tempfile.TemporaryDirectory() as work,
          tempfile.TemporaryDirectory(prefix="inflate_rates_", dir=WORKSPACE) as folder):
        tmp, root = Path(work), Path(folder)
        encoder, _, _ = shard_release.oracle(tmp / "oracle", required)
        programs = {p.name: p for p in zlib_stream.programs(tmp, code, control)}
        (root / "source.rs").write_bytes(code)
        app = release.runtime(root, "rates", code, [label], [label])
        zlib_stream.machine(app)
        programs["rattle_unproved"] = app
        binaries = dict(programs, encoder=encoder)
        hashes = {name: measure.digest(p) for name, p in binaries.items()}
        stamp = tree_hash(root)
        print(json.dumps(dict(binaries=hashes, client=sha256(code).hexdigest()), sort_keys=True), flush=True)
        exercise(tmp, programs, encoder, gdb)
        if (tree_hash(root) != stamp or hashes != {name: measure.digest(p) for name, p in binaries.items()}
                or code != source() or (label, control) != release.inputs(report)
                or shard_release.selected(report) != required):
            raise ValueError("changed release Inflate benchmark")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path, help="release reach for zlib_rs")
    parser.add_argument("--gdb", type=Path, help="trace packed calls separately before timing each case")
    args = parser.parse_args()
    run(args.report.resolve(strict=True), args.gdb)
