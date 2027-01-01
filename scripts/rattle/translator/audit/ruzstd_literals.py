"""Literal headers, real raw, RLE and entropy paths, and treeless reuse."""
import argparse
from collections import Counter
from pathlib import Path
import tempfile

import codec_verdict
from measure import digest
from miniz_trace import observe
from ruzstd_bits_frames import FORWARD, REFILL, listing
from ruzstd_fse import control, upstream
from ruzstd_huffman import TABLE
from ruzstd_inputs import checked
import ruzstd_literal_streams as streams
from ruzstd_literal_streams_mutations import MUTATIONS as STREAMS
import ruzstd_literals_cases as cases
from ruzstd_literals_mutations import MUTATIONS
import ruzstd_literals_source as source
from ruzstd_release import inputs
from verified import WORKSPACE, tree_hash

HEADER = "ruzstd::blocks::literals_section::impl-LiteralsSection::parse_from_header"
LITERALS = "ruzstd::decoding::literals_section_decoder::"
DECODE = LITERALS + "decode_literals"
UNPACK = LITERALS + "decompress_literals"


def machine(app):
    header = listing(app, HEADER)
    decode = listing(app, DECODE)
    body = listing(app, UNPACK)
    if (header.count(FORWARD) != 2 or UNPACK not in decode
            or any(x not in body for x in (TABLE + "read_weights", REFILL, "shlx ", "shrx ", "lzcnt "))):
        raise ValueError("review optimized literal decoder")


def trace(work, app, gdb):
    request, expected, _ = cases.data(cases.simple())
    points = {"header": (HEADER, []), "decode": (DECODE, []), "unpack": (UNPACK, []),
              "weights": (TABLE + "read_weights", []), "refill": (REFILL, []),
              "reader": (FORWARD, ["$rsi", "*(unsigned long*)$rdi"])}
    hits, response = observe(work, app, gdb, request, points)
    actual = Counter(hits)
    if (response != expected or actual != {"header": 14, "decode": 11, "unpack": 9, "weights": 5,
                                           "refill": 20, "reader 2 0": 14, "reader 2 2": 13,
                                           "reader 4 0": 2, "reader 6 4": 2, "reader 5 9": 2}):
        raise ValueError(("review literal trace", actual))
    print("observed literal paths", dict(actual), flush=True)


def run(report, gdb):
    selected = inputs(report)
    original = checked()
    files = source.plain(original)
    main = source.main(original)
    if files != source.plain(selected[1]) or main != source.main(selected[1], release=True):
        raise ValueError("literal source differs")
    fse, huffman = source.fse, source.huffman
    files[huffman.FILE] += (huffman.CASE / "observe.rs").read_text()
    assets = [source.CASE, streams.CASE, huffman.CASE, fse.CASE, fse.reverse.CASE, fse.forward.CASE]
    before = [tree_hash(p) for p in assets]
    with (tempfile.TemporaryDirectory() as name,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="literal_bits_") as stage):
        work, root = Path(name), Path(stage)
        rust, tests = control(work, files, main=main, client=source.CASE / "client.rs")
        source.stage(root, selected[1])
        streams.install(root / "ruzstd")
        stamp = tree_hash(root)
        changes = [("ruzstd/src/blocks/literals_section.rt", *item) for item in MUTATIONS]
        changes.extend(("ruzstd/src/decoding/literals_section_decoder.rt", *item) for item in STREAMS)
        app, harness = codec_verdict.verify_pair(root, "check", "ruzstd", machine, changes)
        upstream(tests, harness)
        hashes = digest(rust), digest(tests), codec_verdict.verdict(app), codec_verdict.verdict(harness)
        request, expected, stats = cases.data(cases.cases())

        def check(actual):
            if actual != expected:
                i = next((i for i, (a, b) in enumerate(zip(actual, expected)) if a != b),
                         min(len(actual), len(expected)))
                raise ValueError(("literal model", i, expected[i:i + 48], actual[i:i + 48]))
            return stats

        codec_verdict.compare({"rust": rust, "checked": app}, "literals", request, check, stats["cases"])
        if gdb:
            trace(work, app, gdb)
        if (selected != inputs(report) or stamp != tree_hash(root) or before != [tree_hash(p) for p in assets]
                or hashes != (digest(rust), digest(tests), codec_verdict.verdict(app), codec_verdict.verdict(harness))):
            raise ValueError("literal inputs changed")
    print("original and Rattle literal sessions matched twice", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("probe", type=Path, help="ruzstd@0.8.3 release probe")
    parser.add_argument("--gdb", help="observe headers, compressed literals and table reads")
    args = parser.parse_args()
    run(args.probe.resolve(strict=True), args.gdb)
