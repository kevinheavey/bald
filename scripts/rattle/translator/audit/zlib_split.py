"""Check the first marker, whole zlib partition and ordered piece decision against Bald."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from struct import iter_unpack
import tempfile

import adler_assembly
from codec_verdict import verify_pair, verdict
import compression
import miniz_source as miniz
from ruzstd_release import execute
import shard_cases
import shard_pool
import shard_pool_release
import shards
from verified import WORKSPACE, tree_hash
import zlib_release
import zlib_split_cases as cases
import zlib_split_source as source
import zlib_split_trace

FILE = "zparts/src/lib.rt"
CALLER = "member/src/lib.rt"
FINAL = "goal returns-clause-accepted"
CLIP = "let hit = (clipped bs p).0 grind"
FIRST = "λ eq. (grind, grind), λ ok. grind (ok.1 i)"
LAST = "get_elem?-eq-get_or bs 0 {n = i + 3} grind) in"
MUTATIONS = [
    (FILE, "bytes.len() - 4 {", "bytes.len() - 3 {", (LAST, LAST, "goal in_bounds-bytes-4")),
    (FILE, "pos > bytes.len()", "pos >= bytes.len()", "goal returns-then-pos-len"),
    (FILE, "bytes[i+2] == 255", "bytes[i+2] == 254", ("let yes : Marker bs i", "let no : Marker bs i")),
    (FILE, "let mut i = 0;", "let mut i = 1;", "goal loop-i-init"),
    (FILE, "return i == pos;", "return i <= pos;", (FIRST, FIRST)),
    (FILE, "confirms(bytes, pos).then_some(pos)", "(!confirms(bytes, pos)).then_some(pos)",
     "grind (k.confirms.ensures.value.0"),
    (FILE, "marker, pieces.len())? + 4;", "marker, pieces.len())? + 3;", ("let same : k.index-2.result", CLIP)),
    (FILE, "raw.len().min(2 * SHARD)", "raw.len().min(2 * SHARD - 1)",
     ("grind (lengths, get_or-drop i hs 0 0)", CLIP)),
    (FILE, "if raw.len() > 2 * SHARD", "if raw.len() >= 2 * SHARD", "goal returns-then-len-clause-rejected"),
    (FILE, "pieces.push(raw);", "pieces.push(&raw[..0]);", FINAL),
    (FILE, "4 << 20", "4 << 19", "goal returns,"),
    (FILE, "stream.len(), 4,", "stream.len(), 3,", FINAL),
    (FILE, r'b"\x78\x01"', r'b"\x78\x9c"', "goal returns-in_err-strip_prefix-clause-rejected"),
    (FILE, "compressed.saturating_mul(8)", "compressed.saturating_mul(9)", "goal returns,"),
    (CALLER, "size as usize];", "size as usize + 1];", FINAL),
    (CALLER, "out, trailer)", "out, &[0, 0, 0, 1])", FINAL),
]


def compare(app, data, answer, which):
    for _ in range(2):
        actual = execute(app, data)
        if actual != answer:
            i = next((i for i, (a, b) in enumerate(zip(actual, answer)) if a != b), min(len(actual), len(answer)))
            raise ValueError((which, "response byte", i, actual[i:i + 40], answer[i:i + 40]))


def probes(app):
    totals = Counter()
    for series in (cases.proposals, cases.partitions):
        request = bytearray()
        answers = bytearray()
        for data, answer, kind in series():
            totals[kind] += 1
            request.extend(data)
            answers.extend(answer)
        compare(app, request, answers, series.__name__)
    print("strict marker checks", json.dumps(totals, sort_keys=True), flush=True)


def exercise(work, programs, encoder, app, gdb):
    counts = Counter()
    strict = sha256()
    pending = {}

    def samples():
        for case in cases.streams(encoder, work, shard_cases.Frames()):
            if case.op == 6:
                yield cases.observations(case)
            yield case

    def matched(case, header, output):
        # Only consume records after exact agreement of all three pool
        # programs, including the translated optimized search.
        if case.op == cases.OBSERVE:
            pending[case.name.removesuffix("-positions")] = output
        if case.op != 6:
            return
        recorded = pending.pop(case.name)
        request, cut, parts = cases.member(case, recorded)
        counts["markers"] += len(recorded) // 4
        counts["declined" if parts is None else "bad_member" if case.code else "accepted"] += 1
        if parts is not None:
            counts["pieces"] += len(parts)
        # Confirm the strict decision against the runtime reply, not just
        # the independently specified case.
        status, _, _ = shard_cases.HEADER.unpack_from(header)
        decision = b"\0" if status else b"\1" + output
        answer = cut + decision
        compare(app, request, answer, case.name)
        for part in (case.name.encode(), request, answer):
            strict.update(len(part).to_bytes(8, "little"))
            strict.update(part)
        if gdb and case.name in ("zlib-pieces", "zlib-bad-adler"):
            offsets = [x for x, in iter_unpack("<I", recorded)]
            zlib_split_trace.trace(work, gdb, programs["rattle_unproved"], app, case, offsets, parts)
            counts["traces"] += 1

    shards.compare(work, programs, samples(), "observed-zlib", callbacks=False, observed=matched)
    if (pending or not all(counts[k] for k in ("markers", "declined", "bad_member", "accepted"))
            or counts["traces"] != (2 if gdb else 0)):
        raise ValueError(("incomplete observations", counts))
    print("whole checked decisions", json.dumps(counts, sort_keys=True), strict.hexdigest(), flush=True)


def run(miniz_report, zlib, pool, gdb=None):
    labels, expected, code = compression.inputs(miniz_report)
    checksum, control = zlib_release.inputs(zlib)
    required, deps, _ = shard_pool_release.inputs(pool)
    for name, unit in expected.items():
        if labels[name] != deps[name] or unit != {k: required[name][k] for k in unit}:
            raise ValueError(("different miniz input", name))
    if checksum != deps["zlib_rs"]:
        raise ValueError("different zlib-rs input")
    assets = [source.CASE, miniz.CASE, miniz.shards.CASE, miniz.vector.CASE, miniz.assembly.CASE,
              miniz.adler_combine.CASE]
    before = [tree_hash(p) for p in assets]
    library = source.library()
    with tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="split_proof_") as dst:
        root = Path(dst)
        source.stage(root, labels, code, checksum)
        stamp = tree_hash(root)
        app, _ = verify_pair(root, "driver", "miniz_oxide", adler_assembly.machine, MUTATIONS)
        binary = verdict(app)
        probes(app)
        with shard_pool.clients(pool, augment=source.observe) as (work, programs, encoder):
            exercise(work, programs, encoder, app, gdb)
        if (stamp != tree_hash(root) or verdict(app) != binary or library != source.library()
                or before != [tree_hash(p) for p in assets]
                or compression.inputs(miniz_report) != (labels, expected, code)
                or zlib_release.inputs(zlib) != (checksum, control)):
            raise ValueError("changed zlib comparison inputs")
    print("checked first-marker partition and piece decisions against all pool programs twice", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("miniz", type=Path, help="release miniz_oxide probe")
    parser.add_argument("zlib", type=Path, help="release zlib_rs reach")
    parser.add_argument("pool", type=Path, help="three-root release compression reach")
    parser.add_argument("--gdb", type=Path, help="also trace AVX2 searches, exact piece lengths and checksums")
    args = parser.parse_args()
    run(*(p.resolve(strict=True) for p in (args.miniz, args.zlib, args.pool)), args.gdb)
