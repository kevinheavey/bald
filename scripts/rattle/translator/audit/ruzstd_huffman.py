"""Verify the selected Huffman reader and compare canonical tables including failed rebuilds."""
import argparse
from collections import Counter
from pathlib import Path
import shutil
import tempfile

import codec_verdict
from measure import digest
from miniz_trace import observe
from ruzstd_bits_frames import FORWARD, REFILL, listing
from ruzstd_fse import control, upstream
from ruzstd_fse_cases import data
import ruzstd_huffman_cases as cases
from ruzstd_huffman_mutations import MUTATIONS
import ruzstd_huffman_source as source
from ruzstd_inputs import checked
from ruzstd_release import inputs
from verified import WORKSPACE, tree_hash

TABLE = "ruzstd::huff0::huff0_decoder::impl-HuffmanTable::"


def machine(app):
    for name in ("read_weights", "build_table_from_weights"):
        asm = listing(app, TABLE + name)
        if not all(op in asm for op in ("lzcnt ", "shlx ")):
            raise ValueError(("review optimized Huffman arithmetic", name))
    window = listing(app, "check::decode")
    if not all(op in window for op in ("shlx ", "shrx ")):
        raise ValueError("review optimized Huffman state updates")


def trace(work, app, gdb):
    request, expected, _ = data(cases.small())
    points = {"read": (FORWARD, ["$rsi", "*(unsigned long*)$rdi"]),
              "refill": (REFILL, []), "decode": ("check::decode", [])}
    for name in ("read_weights", "build_table_from_weights", "reinit_from"):
        points[name] = TABLE + name, []
    hits, response = observe(work, app, gdb, request, points)
    counts = Counter(hit.split()[0] for hit in hits)
    reads = [hit for hit in hits if hit.startswith("read ")]
    if (response != expected or reads[:3] != ["read 4 0", "read 6 4", "read 5 9"]
            or counts != {"read": 42, "read_weights": 34, "build_table_from_weights": 30,
                          "decode": 13, "reinit_from": 10, "refill": 98}):
        raise ValueError(("review Huffman reads", hits))
    print("observed Huffman paths", dict(counts), flush=True)


def aligned(work, root, folder):
    # Compare executables with matching panic locations. This control
    # has the original borrows and no Huffman method contracts.
    source.stage(root, folder, peer=True)
    reference, tests = codec_verdict.verify_pair(root, "check", "ruzstd", machine, [])
    saved = work / "peer"
    shutil.copyfile(reference, saved)
    saved.chmod(0o700)
    if digest(saved) != codec_verdict.verdict(reference):
        raise ValueError("changed peer")
    harness = codec_verdict.verdict(tests)
    for name in ("ruzstd", "check"):
        shutil.rmtree(root / name)
    return saved, harness


def run(report, gdb):
    selected = inputs(report)
    original = checked()
    files = source.plain(original)
    main = source.main(original)
    if files != source.plain(selected[1]) or main != source.main(selected[1], release=True):
        raise ValueError("Huffman inputs differ")
    files[source.FILE] += (source.CASE / "observe.rs").read_text()
    fse = source.fse
    assets = [source.CASE, fse.CASE, fse.reverse.CASE, fse.forward.CASE]
    before = [tree_hash(p) for p in assets]
    with (tempfile.TemporaryDirectory() as name,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="huffman_bits_") as stage):
        work, root = Path(name), Path(stage)
        rust, tests = control(work, files, main=main, client=source.CASE / "client.rs")
        peer, peer_tests = aligned(work, root, selected[1])
        source.stage(root, selected[1])
        stamp = tree_hash(root)
        changes = [("ruzstd/src/huff0/huff0_decoder.rt", *item) for item in MUTATIONS]
        app, harness = codec_verdict.verify_pair(root, "check", "ruzstd", machine, changes)
        upstream(tests, harness)
        hashes = digest(rust), digest(tests), digest(peer), codec_verdict.verdict(app), codec_verdict.verdict(harness)
        if peer.read_bytes() != app.read_bytes() or hashes[-1] != peer_tests:
            raise ValueError(("review named weight borrow", hashes, peer_tests))
        print("identical optimized Huffman clients and harnesses", hashes, flush=True)
        request, expected, stats = data(cases.cases())

        def check(actual):
            if actual != expected:
                i = next((i for i, (a, b) in enumerate(zip(actual, expected)) if a != b),
                         min(len(actual), len(expected)))
                raise ValueError(("Huffman model", i, expected[i:i + 48], actual[i:i + 48]))
            return stats

        programs = {"rust": rust, "peer": peer, "verified": app}
        codec_verdict.compare(programs, "huffman", request, check, stats["cases"])
        if gdb:
            trace(work, app, gdb)
        if (selected != inputs(report) or stamp != tree_hash(root) or before != [tree_hash(p) for p in assets]
                or hashes != (digest(rust), digest(tests), digest(peer), codec_verdict.verdict(app),
                              codec_verdict.verdict(harness))):
            raise ValueError("changed Huffman inputs")
    print("original Rust and both Rattle builds matched twice", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("probe", type=Path, help="ruzstd@0.8.3 release probe")
    parser.add_argument("--gdb", help="trace Huffman, FSE and reader calls")
    args = parser.parse_args()
    run(args.probe.resolve(strict=True), args.gdb)
