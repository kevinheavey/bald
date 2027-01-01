"""Selected sequence parser, scratch reuse and both optimized sequence loops."""
import argparse
from collections import Counter
from pathlib import Path
import re
import subprocess
import tempfile

import codec_verdict
from measure import digest
from miniz_trace import observe
from ruzstd_bits_frames import REFILL, listing
from ruzstd_fse import control
from ruzstd_inputs import checked
from ruzstd_release import inputs
import ruzstd_sequence_rows as rows
import ruzstd_sequences_cases as cases
from ruzstd_sequences_mutations import MARKER, MUTATIONS, ROWS, TABLES, loop_changes
import ruzstd_sequences_source as source
from verified import WORKSPACE, tree_hash

HEADER = "ruzstd::blocks::sequence_section::impl-SequencesHeader::parse_from_header"
SEQUENCES = "ruzstd::decoding::sequence_section_decoder::decode_sequences"
TABLE = "ruzstd::fse::fse_decoder::impl-FSETable::"


def upstream(tests, harness):
    reverse = "bit_io::bit_reader_reverse::test::it_works"
    default = "decoding::sequence_section_decoder::test_ll_default"
    names = harness.with_name("ruzstd.tests.test-list").read_text().splitlines()
    entries = dict(re.fullmatch(r"([0-9a-f]{1,16}) ruzstd::(.+)", name).groups() for name in names)
    if len(names) != 2 or set(entries.values()) != {reverse, default}:
        raise ValueError(("different sequence tests", names))
    log, counts = cases.DEFAULTS[0]
    table = "".join(f"{i:3}: {s:3} {n:3} {base:3}\n"
                    for i, (s, n, base) in enumerate(cases.fse.spread(log, counts))).encode()
    for _ in range(2):
        baseline = subprocess.run([tests, "--test-threads=1", "--nocapture"], capture_output=True,
                                  timeout=30, check=True)
        if (baseline.stderr or f"test {reverse} ... ok\n".encode() not in baseline.stdout
                or f"test {default} ... ".encode() + table + b"ok\n" not in baseline.stdout
                or b"2 passed; 0 failed;" not in baseline.stdout):
            raise ValueError("unexpected sequence control tests")
        for token, name in entries.items():
            result = subprocess.run([harness, token], capture_output=True, timeout=30)
            if result.returncode != 50 or result.stderr or result.stdout != (table if name == default else b""):
                raise ValueError(("sequence test failed", name, result))
    print("checked both original tests including all 64 printed entries", flush=True)


def machine(app):
    body = listing(app, SEQUENCES)
    base, = re.findall(r"^([0-9a-f]+) <" + re.escape(SEQUENCES) + r">:", body, re.M)
    sites = re.findall(
        r"^\s*([a-f0-9]+):\s+cmp\s+\$0x38,%(\w+)\s*\n\s*[a-f0-9]+:\s+jbe\s+([a-f0-9]+) [^\n]*\n"
        r"\s*([a-f0-9]+):", body, re.M)
    if (len(sites) != 2 or body.count(TABLE + "build_decoder>") != 3
            or any(x not in body for x in [REFILL, "shlx ", "shrx "])):
        raise ValueError("review sequence dispatch")
    return int(base, 16), sites


def trace(work, app, gdb):
    base, sites = machine(app)
    points = {"header": (HEADER, []), "decode": (SEQUENCES, []), "build": (TABLE + "build_decoder", []),
              "table": (TABLE + "build_decoding_table", []), "refill": (REFILL, [])}
    offsets = {}
    for i, (probe, reg, packed, split) in enumerate(sites):
        # GDB versions disagree on the names of the low byte registers.
        full = {"al": "rax", "bl": "rbx", "cl": "rcx", "dl": "rdx", "sil": "rsi", "dil": "rdi"}
        if re.fullmatch(r"r(?:[89]|1[0-5])b", reg):
            full[reg] = reg[:-1]
        for label, pc in [("width", probe), ("packed", packed), ("split", split)]:
            name = f"{label}{i}"
            points[name] = SEQUENCES, ["$" + full[reg] + " & 255"] if label == "width" else []
            offsets[name] = int(pc, 16) - base
    if len(set(offsets.values())) != 6 or min(offsets.values()) <= 0:
        raise ValueError("review sequence split sites")
    widths = (56, 57, 63)
    examples = [[cases.boundary(w, rle)] for rle in (False, True) for w in widths]
    request, expected, _ = cases.data(examples)
    hits, response = observe(work, app, gdb, request, points, offsets=offsets)
    branches = [x for x in hits if x.startswith(("width", "packed", "split"))]
    # Site order in the binary is independent of input order. Either
    # layout is fine if the two sets of requests hit distinct sites.
    first = int(branches[0][5])
    order = [event for i in (first, 1 - first) for w in widths
             for event in (f"width{i} {w}", f"packed{i}" if w <= 56 else f"split{i}")]
    other = Counter(x for x in hits if not x.startswith(("width", "packed", "split")))
    if (response != expected or branches != order
            or other != {"decode": 6, "header": 6, "table": 9, "build": 1, "refill": 10}):
        raise ValueError(("sequence split trace", hits))
    print("observed both sequence loops", branches, other, flush=True)


def run(report, gdb):
    selected = inputs(report)
    original = checked()
    files = source.plain(original)
    main = source.main(original)
    if files != source.plain(selected[1]) or main != source.main(selected[1], release=True):
        raise ValueError("sequence source differs")
    fse = source.fse
    assets = [source.CASE, rows.CASE, fse.CASE, fse.reverse.CASE, fse.forward.CASE]
    before = [tree_hash(p) for p in assets]
    with (tempfile.TemporaryDirectory() as name,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="sequence_bits_") as stage):
        work, root = Path(name), Path(stage)
        rust, tests = control(work, files, main=main, client=source.CASE / "client.rs")
        source.stage(root, selected[1])
        rows.install(root / "ruzstd", activate=True)
        stamp = tree_hash(root)
        changes = [("ruzstd/src/blocks/sequence_section.rt", *item) for item in MUTATIONS]
        decoder = "ruzstd/src/decoding/sequence_section_decoder.rt"
        changes.extend((decoder, *item) for item in [*ROWS, *TABLES, *MARKER, *loop_changes(root / decoder)])
        app, harness = codec_verdict.verify_pair(root, "check", "ruzstd", machine, changes)
        upstream(tests, harness)
        hashes = digest(rust), digest(tests), codec_verdict.verdict(app), codec_verdict.verdict(harness)
        request, expected, stats = cases.data(cases.cases())

        def check(actual):
            if actual != expected:
                i = next((i for i, (a, b) in enumerate(zip(actual, expected)) if a != b),
                         min(len(actual), len(expected)))
                raise ValueError(("sequence model", i, expected[i:i + 48], actual[i:i + 48]))
            return stats

        codec_verdict.compare({"rust": rust, "checked": app}, "sequences", request, check, stats["cases"])
        if gdb:
            trace(work, app, gdb)
        if (selected != inputs(report) or stamp != tree_hash(root) or before != [tree_hash(p) for p in assets]
                or hashes != (digest(rust), digest(tests), codec_verdict.verdict(app), codec_verdict.verdict(harness))):
            raise ValueError("sequence inputs changed")
    print("original and Rattle sequence sessions matched twice", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("probe", type=Path, help="ruzstd@0.8.3 release probe")
    parser.add_argument("--gdb", help="trace 56-, 57- and 63-bit triples in both sequence loops")
    args = parser.parse_args()
    run(args.probe.resolve(strict=True), args.gdb)
