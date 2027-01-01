"""Exercise BFD decoder fallback and check the cursor policy over complete and failed attempts."""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import chain
import json
from pathlib import Path
import subprocess
import tempfile

from codec_verdict import verify_pair, verdict
import compression
import miniz_source
import miniz_trace
import shard_pool
import shard_pool_release
import shard_trace
import shards
from verified import WORKSPACE, tree_hash
import zlib_member_cases as cases
import zlib_member_source as source
from zlib_split import compare


FILE = "members/src/lib.rt"
ADVANCE = "members-loop-i-preserved k = grind"
MISMATCH = "members-returns-then-written-size-clause-policy k = grind"
FILLED = "members-returns-clause-policy k = grind"
GUARD = "members-returns-then-produced-size-clause-policy k = grind"
MUTATIONS = [
    (FILE, "saturating_mul(1032)", "saturating_mul(1031)", "goal returns,"),
    (FILE, "saturating_add(64)", "saturating_add(65)", "goal returns,"),
    (FILE, "usize = 4096;", "usize = 4097;", ("error: `native_zlib` has goals", "goal returns-then-z-ne255")),
    (FILE, "written == Some(room)", "written != Some(room)", "goal returns,"),
    (FILE, "z.0 == END", "z.0 == 1", "goal returns,"),
    (FILE, "z.1 != 0", "z.2 != 0", "goal returns,"),
    (FILE, "status != DONE", "status == DONE", "goal returns-then-consumed-eq0"),
    (FILE, "|| consumed == 0", "|| produced == 0", "goal returns-then-produced-eq0"),
    (FILE, "return (2, 0, 0);", "return (3, 0, 0);", "goal returns-then-consumed-eq0"),
    (FILE, "if m.0 != SKIP", "if m.0 == SKIP", "goal returns-then-m-eq255"),
    (FILE, "return (0, counts.0, counts.1);", "return (0, counts.1, counts.0);", "goal returns-in-Some-clause-progress"),
    (FILE, "consumed > stream.len()", "consumed >= stream.len()", GUARD),
    (FILE, "produced > size - written", "produced >= size - written", GUARD),
    (FILE, "written += produced;", "written += 0;", (ADVANCE, MISMATCH)),
    (FILE, "stream = &stream[consumed..];", "stream = &stream[0..];", (ADVANCE, FILLED, "goal loop-i-smaller")),
    (FILE, "written == size || stream.is_empty()", "written == size && stream.is_empty()", ADVANCE),
    (FILE, "if written != size", "if written == size", (MISMATCH, FILLED, "goal returns-then-written-size-clause-bounds")),
    (FILE, "return (0, 0, size as usize, 0);", "return (0, stream.len(), size as usize, 0);",
     "goal returns-then-native_zlib-clause-shortcut"),
    (FILE, "if native_zlib(size as usize, native)", "if native_zlib(size as usize, None)", "goal returns-clause-shortcut"),
]
TRACE = {"whole-4096", "retry-4095", "retry-4096", "retry-bad-4096", "dict-4096", "retry-cut-4097"}
DECOMPRESS = "miniz_oxide::inflate::core::decompress_with_limit"


def machine(app):
    names = {line.split()[-1] for line in subprocess.check_output(["nm", "--defined-only", app], text=True).splitlines()}
    needed = {"bfd::miniz", "members::members", DECOMPRESS, "adler2::algo::impl-Adler32::compute"}
    if (not needed <= names or any(n.startswith(("zlib_rs::", "libdeflater::")) for n in names)):
        raise ValueError(("review checked member calls", needed - names))


def trace(work, gdb, guest, app, case, request, expected, calls, decision):
    steps = Counter(c.kind for c in calls)
    count = decision[-1]
    targets = {
        "libdeflate_sys::libdeflate_zlib_decompress::adapter": steps[cases.NATIVE],
        "parcodec::zlib_member": count,
        "parcodec::fast_zlib_member": steps[cases.FAST],
        "zlib_rs::stable::impl-Inflate::decompress_uninit": steps[cases.FAST],
        DECOMPRESS: steps[cases.MINIZ],
    }
    shard_trace.observe(work, gdb, "rattle_unproved", guest, case, targets)
    hits, answer = miniz_trace.observe(work, app, gdb, request, {
        "miniz": ("bfd::miniz", []), "decompress": (DECOMPRESS, []), "walk": ("members::members", []),
    })
    want = ["miniz", "decompress"] * steps[cases.MINIZ] + ["walk"] * bool(count)
    if hits != want or answer != expected:
        raise ValueError((case.name, "changed checked decoder events", hits, want))
    print("strict", case.name, hits, flush=True)


def probes(app):
    for group in (cases.gates, cases.proposals):
        requests, answers = zip(*group())
        data, expected = b"".join(requests), b"".join(answers)
        compare(app, data, expected, group.__name__)
        print(group.__name__, len(answers), "matched twice", Counter(row[0] for row in answers),
              sha256(expected).hexdigest(), flush=True)


def exercise(work, programs, app, gdb):
    counts = Counter()
    log = sha256()
    pending = {}

    def samples():
        for case in chain(cases.retry_cases(), cases.blocks()):
            yield cases.observation(case)
            yield case

    def matched(case, header, output):
        if case.op == cases.OBSERVE:
            pending[case.name.removesuffix("-observe")] = header, output
            return
        first, record = pending.pop(case.name)
        if header != first:
            raise ValueError((case.name, "changed diagnostic"))
        request, answer, calls, d = cases.checked(case, record, header, output)
        compare(app, request, answer, case.name)
        if gdb and case.name in TRACE:
            trace(work, gdb, programs["rattle_unproved"], app, case, request, answer, calls, d)
            counts["traces"] += 1
        for part in (case.name.encode(), request, answer):
            log.update(len(part).to_bytes(8, "little"))
            log.update(part)
        counts["cases"] += 1
        counts["result_" + str(d[0])] += 1
        counts["members"] += d[3]
        counts["ignored_suffix"] += int(not d[0] and d[3] and d[1] < len(case.wire))
        for i, call in enumerate(calls):
            key = ("native", "fast", "miniz")[call.kind]
            counts[key + "_" + str(call.status)] += 1
            if call.kind == cases.MINIZ and i and calls[i - 1].kind == cases.FAST and calls[i - 1].status != 2:
                counts["retry"] += 1
                counts["retry_nonzero"] += int(any(calls[i - 1].out))
            if call.kind == cases.NATIVE and call.status == 0:
                counts["shortcut" if call.made == case.size else "restart"] += 1
    shards.compare(work, programs, samples(), "bfd-observed", callbacks=False, observed=matched)
    if (pending or counts["traces"] != (len(TRACE) if gdb else 0)
            or not all(counts[k] for k in ("retry_nonzero", "shortcut", "restart", "ignored_suffix",
                                           "fast_3", "miniz_2", "result_1", "result_3"))):
        raise ValueError(("incomplete decoder exercise", counts))
    print("checked BFD comparison", json.dumps(counts, sort_keys=True), log.hexdigest(), flush=True)


def run(report, pool, gdb):
    labels, expected, code = compression.inputs(report)
    required, deps, _ = shard_pool_release.inputs(pool)
    for name, unit in expected.items():
        if labels[name] != deps[name] or unit != {k: required[name][k] for k in unit}:
            raise ValueError(("different miniz input", name))
    assets = (source.CASE, miniz_source.CASE)
    stamp = [tree_hash(p) for p in assets]
    with tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="bfd_proof_") as d:
        root = Path(d)
        source.stage(root)
        source.complete(root, labels)
        before = tree_hash(root)
        app, _ = verify_pair(root, "bfd", "miniz_oxide", machine, MUTATIONS)
        binary = verdict(app)
        probes(app)
        with shard_pool.clients(pool, augment=source.observe) as (work, programs, _):
            exercise(work, programs, app, gdb)
        if (verdict(app) != binary or tree_hash(root) != before or stamp != [tree_hash(p) for p in assets]
                or compression.inputs(report) != (labels, expected, code)):
            raise ValueError("changed checked BFD client or inputs")
    print("checked BFD member choices over observations with real miniz calls", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("miniz", type=Path, help="release miniz_oxide probe")
    parser.add_argument("pool", type=Path, help="three-root compression reach")
    parser.add_argument("--gdb", type=Path, help="trace the original and checked decoder choices")
    args = parser.parse_args()
    run(args.miniz.resolve(strict=True), args.pool.resolve(strict=True), args.gdb)
