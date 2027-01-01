"""Verify the Zstd fallback policy and compare the reader, validator and every decoder read."""
import argparse
from collections import Counter
from dataclasses import replace
from hashlib import sha256
import json
from pathlib import Path
from struct import pack
import tempfile

from codec_verdict import verify_pair, verdict
import dwarf_release
import measure
import shard_pool
import shard_pool_release
import shards
from verified import WORKSPACE, tree_hash
from zlib_split import compare
import zstd_fallback_cases as cases
import zstd_fallback_source as source
import zstd_fallback_trace as trace
import zstd_native_source
import zstd_reads
import zstd_replay as replay

FILE = "progress/src/lib.rt"
RETURN = "replay-returns-then-code-le4-clause-policy k = grind"
ADVANCE = "grind only (k.i.is, k.loop-i.invariant, whole,"
MUTATIONS = [
    (FILE, "if spare >= 32", "if spare > 32", "goal returns-clause-ready,"),
    (FILE, "else if initial", "else if !initial", "goal returns-clause-probe,"),
    (FILE, "kept > 32", "kept >= 32", "goal returns-clause-policy,"),
    (FILE, "maximum.min(spare)", "maximum.max(spare)", "goal returns-clause-fits,"),
    (FILE, "if got == maximum", "if got != maximum", "goal returns-clause-policy,"),
    (FILE, "maximum.saturating_mul(2)", "maximum.saturating_mul(3)", "goal returns-clause-policy,"),
    (FILE, "header[offset + 2]", "header[offset + 1]", "grind (get_elem?-eq-get_or a 0 {n = i},"),
    (FILE, "written as u64 > size", "written as u64 >= size", "goal returns-then-written-size-clause-policy,"),
    (FILE, "written as u64 == size", "written as u64 <= size", "goal returns-then-written-size-clause-policy,"),
    (FILE, "field(header, 0) & !0xf", "field(header, 0) & !0x7", "goal returns-then-field-eq407710288-clause-policy,"),
    (FILE, "field(header, 4)", "field(header, 3)", "goal returns-then-field-eq407710288-clause-policy,"),
    (FILE, "length <= rest.len()", "length < rest.len()", "goal returns-then-field-eq407710288-clause-policy,"),
    (FILE, "8 + length", "7 + length", "goal returns-then-field-eq407710288-clause-policy,"),
    (FILE, "size + 1 - written", "size + 2 - written", "goal returns-clause-take,"),
    (FILE, "count != plan.1", "count < plan.1", "goal returns-then-plan-eq5-clause-bounds,"),
    (FILE, "end < pos", "end <= pos", "goal returns-then-made-written-clause-policy,"),
    (FILE, "end > n", "end >= n", "goal returns-then-made-written-clause-policy,"),
    (FILE, "made < written", "made <= written", "goal returns-then-made-written-clause-policy,"),
    (FILE, "end - pos == count", "end - pos <= count", "goal returns-then-plan-eq5-clause-skip,"),
    (FILE, "made - written > count", "made - written >= count", "goal returns-then-made-count-clause-policy,"),
    (FILE, "3 if made == written", "3 if made >= written", "goal returns-clause-read,"),
    (FILE, "6 if end > pos", "6 if end >= pos", "goal returns-clause-bounds,"),
    (FILE, "if action.0 <= 2", "if action.0 < 2", "replay-returns-then-i-len-clause-policy k = grind"),
    (FILE, "return (9, pos, written, i)", "return (0, pos, written, i)",
     ("goal returns-then-code-eq9-clause-complete,", "goal returns-then-code-eq9-clause-accepted,")),
    (FILE, "if i == rows.len() { code }", "if i <= rows.len() { code }",
     (RETURN, "goal returns-then-code-le4-clause-complete,")),
    (FILE, "pos = row.1;", "pos = row.2;", (RETURN, ADVANCE, "goal loop-i-smaller,")),
    (FILE, "written = row.2;", "written = row.1;", (RETURN, ADVANCE, "goal returns-then-code-le4-clause-limits,")),
]


def probes(app):
    for model in (zstd_reads, replay):
        queries, answers = zip(*model.proposals())
        data, expected = b"".join(queries), b"".join(answers)
        compare(app, data, expected, model.__name__)
        print(model.__name__, len(queries), sha256(expected).hexdigest(), "twice", flush=True)


def combined():
    for case in cases.samples():
        if case.validator is not None:
            yield cases.validation(case)
        yield cases.observation(case)
        yield case


def exercise(work, programs, app, gdb):
    counts = Counter()
    steps = Counter()
    data = bytearray()
    expected = bytearray()
    digest = sha256()
    pending = {}
    strict = trace.targets(app)

    def flush():
        if data:
            compare(app, bytes(data), bytes(expected), "observed reader")
            digest.update(expected)
            data.clear()
            expected.clear()

    def matched(case, header, output):
        if case.op == 37:
            counts["validator"] += 1
            counts["validator_ok" if case.first else "validator_no"] += 1
            data.extend(pack("<BQ", 3, case.size) + replay.blob(case.wire))
            expected.extend(bytes([case.first]) + replay.blob(output))
        elif case.op == 36:
            pending[case.name.removesuffix("-observed")] = header, output
        else:
            h, record = pending.pop(case.name)
            if h != header:
                raise ValueError((case.name, "observing changed reader status"))
            result = replay.checked(case, header, output, record)
            case.retained(result)
            data.extend(result.request)
            expected.extend(result.expected)
            if gdb and case.name in trace.TRACE:
                trace.trace(work, programs["rattle_unproved"], app, gdb, case, result, strict)
                counts["traces"] += 1
            counts["reader"] += 1
            counts[("oversize", "missing", "native", "direct", "stream")[result.route]] += 1
            counts["native_calls"] += len(result.calls)
            if result.fixed:
                made, _, _ = replay.direct(result.fixed, case.size)
                counts["direct_error" if made is None else "direct_exact" if made == case.size else "direct_short"] += 1
            if result.terminal:
                code, pos, written, _ = result.terminal
                counts[("complete", "wrong", "cut_skip", "init_error", "read_error")[code]] += 1
                counts["read_failure_with_bytes"] += int(code == replay.READ and written > 0)
                counts["stopped_early"] += int(code == replay.WRONG and pos < len(case.wire))
                counts["retained"] += written
                counts["reads"] += len(result.reads)
                steps.update(row[0] for row in result.rows)
        if len(data) + len(expected) >= 12 << 20:
            flush()

    shards.compare(work, programs, combined(), "zstd-fallback", callbacks=False, observed=matched)
    flush()
    if (pending or counts["traces"] != (len(trace.TRACE) if gdb else 0)
            or not all(counts[k] for k in ("oversize", "missing", "native", "stream", "direct_error", "direct_exact",
                                           "direct_short", "complete", "wrong", "cut_skip", "init_error",
                                           "read_failure_with_bytes", "stopped_early", "validator_ok", "validator_no"))
            or set(steps) != {replay.INIT, replay.READ, replay.SKIP, replay.FRAME}):
        raise ValueError(("missing fallback coverage", counts, steps))
    print("reader replay", json.dumps(counts, sort_keys=True), dict(steps), digest.hexdigest(), flush=True)


def timings(work, programs):
    monitor = measure.monitor(work)
    names = {"direct-native", "direct-checksum", "gate-4194304--1"}
    for case in cases.samples():
        if case.name in names:
            names.remove(case.name)
            shards.time_case(work, monitor, programs, replace(case, threads=1), iterations=12, repeats=6)
    if names:
        raise ValueError(("missing timed workloads", names))


def run(validator, pool, gdb, bench):
    labels, _ = dwarf_release.select(validator)
    _, application, _ = shard_pool_release.inputs(pool)
    source.bind(labels, application)
    stamp = [tree_hash(p) for p in (source.CASE, zstd_native_source.CASE)]
    with tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="zstd_reader_") as name:
        root = Path(name)
        source.stage(root, labels)
        before = tree_hash(root)
        app, tests = verify_pair(root, "frames", "ruzstd", trace.machine, MUTATIONS)
        binaries = verdict(app), verdict(tests)
        probes(app)
        with shard_pool.clients(pool, augment=source.observe) as (work, programs, _):
            exercise(work, programs, app, gdb)
            if bench:
                timings(work, programs)
        if (binaries != (verdict(app), verdict(tests)) or tree_hash(root) != before
                or labels != dwarf_release.select(validator)[0]
                or stamp != [tree_hash(p) for p in (source.CASE, zstd_native_source.CASE)]):
            raise ValueError("changed fallback inputs")
    print("checked Zstd fallback replay with observed native results and separate validator policy", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("validator", type=Path, help="bald-validate-compression release probe")
    parser.add_argument("pool", type=Path, help="three-root compression reach")
    parser.add_argument("--gdb", type=Path, help="check native calls, direct buffers and individual reads")
    parser.add_argument("--bench", action="store_true")
    args = parser.parse_args()
    run(args.validator.resolve(strict=True), args.pool.resolve(strict=True), args.gdb, args.bench)
