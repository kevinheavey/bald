"""Check the exact native Zstd decisions and compare full writes and cursors with Cargo."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile

from codec_verdict import verify, verdict
import shard_pool
import shards
from verified import WORKSPACE, tree_hash
from zlib_split import compare
import zstd_native_cases as cases
import zstd_native_source as source
import zstd_native_trace as trace


FILE = "flow/src/lib.rt"
ADVANCE = "streaming-loop-i-preserved k = grind"
CURSORS = ("streaming-returns-then-code-ne1-clause-policy k = grind", ADVANCE, "goal loop-i-smaller")
DONE = """    if remaining == 0 && pos == n {
        return if made == len { 0 } else { 2 };
    }
"""
STALL = """    if pos == start && made == written {
        return 4;
    }
"""
MUTATIONS = [
    (FILE, "    23\n}", "    24\n}", "goal returns,"),
    (FILE, "if len < 4096", "if len <= 4096", "goal returns-then-len-le4096-clause-bulk,"),
    (FILE, "n.saturating_mul(8) {", "n.saturating_mul(9) {", "goal returns-clause-bulk,"),
    (FILE, "if len >= 128 << 10", "if len > 128 << 10", "goal returns-then-len-saturating_mul-clause-stream,"),
    (FILE, "answer == Some(len)", "answer != Some(len)", "goal returns,"),
    (FILE, "(4 << 20..=", "(4 << 20..", "goal returns,"),
    (FILE, "written == capacity", "written != capacity", "goal returns-then-written-len-clause-amount,"),
    (FILE, "written.max(128 << 10)", "written.max(64 << 10)", "goal returns-then-written-len-clause-amount,"),
    (FILE, "written + (len - written)", "0 + (len - written)", "goal returns-then-written-len-clause-amount,"),
    (FILE, "row.0 < need", "row.0 <= need", "goal returns-then-row-capacity-clause-policy,"),
    (FILE, "row.0 > len", "row.0 >= len", "goal returns-then-row-len-clause-policy,"),
    (FILE, "pos < start", "pos <= start", "goal returns-then-remaining-gt2-clause-policy,"),
    (FILE, "made > row.0", "made > len", "goal returns-then-remaining-eq2-clause-policy,"),
    (FILE, "remaining == 0 && pos == n", "remaining == 0 || pos == n", "goal returns-then-pos-n-clause-policy,"),
    (FILE, "remaining == 2", "remaining == 1", "goal returns-then-remaining-eq1-clause-policy,"),
    (FILE, "return if made == len", "return if made <= len", "goal returns-then-pos-n-clause-policy,"),
    (FILE, "pos == start && made == written", "pos == start || made == written",
     "goal returns-then-made-written-clause-policy,"),
    (FILE, "pos = row.1;", "pos = row.2;", CURSORS),
    (FILE, "written = row.2;", "written = row.1;", CURSORS),
    (FILE, "capacity = row.0;", "capacity = written;", ADVANCE),
    (FILE, "return (9, pos, written, i);", "return (0, pos, written, i);", "goal returns-then-i-len-clause-policy,"),
    (FILE, "if size > 1 << 32", "if size >= 1 << 32", "goal returns-then-size-clause-oversized,"),
    (FILE, "if n == 0", "if n == 1", "goal returns-then-n-eq1-clause-missing,"),
    (FILE, "if exact(len, bulk)", "if exact(n, bulk)", "goal returns-then-exact-clause-accepted,"),
    (FILE, "if streaming(len, n, rows).0 == 0", "if streaming(len, n, rows).0 != 0",
     "goal returns-then-streaming-ne0-clause-accepted,"),
    (FILE, "if direct(len, n)", "if direct(n, len)", "goal returns-clause-fixed,"),
    (FILE, DONE + STALL, STALL + DONE, "goal returns-then-made-written-clause-policy,"),
]


def machine(app):
    symbols = subprocess.check_output(["nm", "--defined-only", app], text=True)
    if " T flow::streaming\n" not in symbols or "zstd_sys::" in symbols or "ruzstd::" in symbols:
        raise ValueError("review the checked native-decision binary")


def probes(app):
    queries, answers = zip(*cases.proposals())
    data, expected = b"".join(queries), b"".join(answers)
    compare(app, data, expected, "streaming proposals")
    counts = Counter(a[-1] for a in answers)
    print("plans", len(queries), counts, sha256(expected).hexdigest(), "twice", flush=True)


def exercise(work, programs, app, gdb):
    counts, errors = Counter(), Counter()
    data = bytearray()
    expected = bytearray()
    pending = {}

    def samples():
        for case in cases.samples():
            yield cases.observation(case)
            yield case

    def matched(case, header, output):
        if case.op in (34, 35):
            pending[case.name.removesuffix("-observed")] = header, output
            return
        h, record = pending.pop(case.name)
        if h != header:
            raise ValueError((case.name, "changed native result"))
        (query, answer), log, route = cases.checked(case, record, header, output)
        data.extend(query)
        expected.extend(answer)
        if gdb and case.name in trace.TRACE:
            trace.trace(work, programs["rattle_unproved"], gdb, case, log, route)
            counts["traces"] += 1
        counts["cases"] += 1
        counts["calls"] += len(log)
        counts[("declined", "bulk", "streaming")[route]] += 1
        if route == 2:
            code = cases.ANSWER.unpack(answer)[4]
            counts["end_" + str(code)] += 1
        elif route == 1 and not header[0]:
            counts["bulk_exact"] += 1
        for event in log:
            counts["initialized"] += len(event.data)
            if not event.ok:
                errors[event.value - (1 << 64)] += 1
            if event.streaming:
                counts["reserve"] += int(event.request != 0)
                if event.ok:
                    counts["input_only"] += int(event.pos != event.start and event.written == event.made)
                    counts["output_only"] += int(event.pos == event.start and event.written != event.made)
                    counts["after_full"] += int(event.pos > event.start and event.written == case.size)

    shards.compare(work, programs, samples(), "native-observed", callbacks=False, observed=matched)
    compare(app, bytes(data), bytes(expected), "observed native choices")
    if (pending or counts["traces"] != (len(trace.TRACE) if gdb else 0)
            or not all(counts[k] for k in ("input_only", "after_full", "reserve", "declined", "bulk_exact",
                                           "end_0", "end_2", "end_3", "end_4"))):
        raise ValueError(("missing native cases", counts))
    print("native replay", json.dumps(counts, sort_keys=True), dict(errors), sha256(expected).hexdigest(), flush=True)


def run(pool, gdb):
    stamp, original = tree_hash(source.CASE), source.sources()
    with tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="zstd_native_") as name:
        root = Path(name)
        source.stage(root)
        before = tree_hash(root)
        app, _ = verify(root, "stream", machine, MUTATIONS)
        binary = verdict(app)
        probes(app)
        with shard_pool.clients(pool, augment=source.observe) as (work, programs, _):
            exercise(work, programs, app, gdb)
        if (verdict(app) != binary or tree_hash(root) != before or stamp != tree_hash(source.CASE)
                or original != source.sources()):
            raise ValueError("changed Zstd inputs")
    print("checked the streaming policy against observed native decoder calls", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pool", type=Path, help="three-root compression reach")
    parser.add_argument("--gdb", type=Path, help="check actual native parameters and cursors at each call")
    args = parser.parse_args()
    run(args.pool.resolve(strict=True), args.gdb)
