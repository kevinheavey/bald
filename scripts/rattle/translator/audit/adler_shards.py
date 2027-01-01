"""Check the complete sharded zlib trailer decision from decoded bytes."""
import argparse
import json
from pathlib import Path
import tempfile

import adler_check
import adler_combine
import adler_shard_cases as cases
import adler_shards_source as source
from measure import digest
from verified import WORKSPACE, tree_hash
import zlib_release as release
from zlib_stream import machine

MUTATIONS = [
    ("fold(1,", "fold(0,", "the two types differ"),
    ("adler32_combine(a, b,", "adler32_combine(b, a,", "k.fold-sum.ensures.value"),
    ("chunk.len() as u64", "SHARD as u64", "k.fold-sum.ensures.value"),
    ("let sum = sums?", "let sum = sums.unwrap_or_default()", "returns-clause-rejected"),
    ("from_be_bytes", "from_le_bytes", "grind` found no proof"),
    ("256 << 10", "128 << 10", "`checked` has goals"),
    ("adler32_avx2_help(1,", "adler32_avx2_help(0,", "k.adler32_avx2_help.ensures.sums"),
]


def run(report):
    label, control = release.inputs(report)
    flags, src = adler_combine.source()
    for file in ["adler32.rs", "adler32/avx2.rs"]:
        if (control / file).read_bytes() != (src / file).read_bytes():
            raise ValueError(("different release source", file))
    before = [tree_hash(p) for p in (source.CASE, source.vector.CASE, adler_combine.CASE)]
    with (tempfile.TemporaryDirectory() as d, tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="shard_proof_") as a,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="public_sum_") as b):
        work, root, raw = Path(d), Path(a), Path(b)
        target = source.stage(root, src, label)
        stamp = tree_hash(root)
        original = source.reference()
        programs = {
            "cargo": adler_check.rust(work, flags, "cargo", original.decode()),
            "strict_rattle": adler_check.verify(root, target, "shardcheck", "combine", MUTATIONS),
            "automatic_unproved": release.runtime(raw, "publicsum", original, [label], [label]),
        }
        machine(programs["automatic_unproved"])
        hashes = {name: digest(p) for name, p in programs.items()}
        print(json.dumps(hashes, sort_keys=True), flush=True)
        requests, expected, info = cases.data(cases.samples())
        print(json.dumps(info, sort_keys=True), flush=True)
        adler_check.execute(work, programs, requests, expected, cases.validate)
        if (tree_hash(root) != stamp or release.inputs(report) != (label, control)
                or [tree_hash(p) for p in (source.CASE, source.vector.CASE, adler_combine.CASE)] != before
                or source.reference() != original or hashes != {name: digest(p) for name, p in programs.items()}):
            raise ValueError("checksum sources or programs changed")
    print("checked Rust, strict and automatic unproved checksum decisions")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path, help="release reach or standalone zlib-rs probe")
    run(parser.parse_args().report.resolve(strict=True))
