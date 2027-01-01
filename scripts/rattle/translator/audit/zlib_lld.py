"""Verify size and retry decisions for the single-member zlib arm of inflate."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile

from codec_verdict import verify_pair, verdict
import compression
import miniz_library
import miniz_source
import shard_pool
import shard_pool_release
import shards
from verified import WORKSPACE, tree_hash
import zlib_lld_cases as cases
import zlib_lld_source as source
import zlib_lld_trace as trace
from zlib_split import compare


DISPATCH = "dispatch/src/lib.rt"
BOUNDED = "miniz_oxide/src/inflate/bounded.rt"
MUTATIONS = [
    (DISPATCH, "if size > 1 << 32", "if size >= 1 << 32", "goal returns-then-size-clause-limit"),
    (DISPATCH, "saturating_mul(8)", "saturating_mul(9)", "goal returns,"),
    (DISPATCH, "FAST_ZLIB_MIN..=", "FAST_ZLIB_MIN..", "goal returns,"),
    (DISPATCH, "if members::native_zlib(len, native)", "if !members::native_zlib(len, native)",
     "goal returns-then-not-native_zlib-clause-native"),
    (DISPATCH, "&& written == len", "&& written <= len", "goal returns-then-written-len-clause-fast"),
    (DISPATCH, "return 1;", "return 2;", "goal returns-then-native_zlib-clause-native"),
    (DISPATCH, "return 2;", "return 1;", "goal returns-then-written-len-clause-fast"),
    (DISPATCH, "return (op, Outcome::Oversized)", "return (op, Outcome::Inconsistent)",
     "goal returns-then-op-eq0-clause-limit"),
    (DISPATCH, "if snapshot.len() as u64 == size", "if snapshot.len() as u64 != size",
     "goal returns-then-op-ne3-clause-replay"),
    (DISPATCH, "if bytes.len() as u64 != size", "if bytes.len() as u64 == size",
     "goal returns-then-len-size-clause-short"),
    (DISPATCH, "stream, size as usize)", "stream, stream.len())", "goal returns-in-Err-clause-error"),
    (BOUNDED, "input.len().saturating_mul(2)", "input.len().saturating_mul(3)", "goal loop-status-init"),
    (BOUNDED, "ret.len().saturating_mul(2)", "ret.len().saturating_mul(3)",
     "grind (pow-add 2 (r + 1) 1, mul_assoc n (2 ^ (r + 1)) 2)"),
    (BOUNDED, "inflate_flags::TINFL_FLAG_PARSE_ZLIB_HEADER, max_size)",
     "inflate_flags::TINFL_FLAG_PARSE_ZLIB_HEADER, usize::MAX)", "goal returns-clause-size"),
    (BOUNDED, "Err(DecompressError { status, output })", "Err(DecompressError { status, output: Vec::new() })",
     "goal returns,"),
    (BOUNDED, "_ => return decompress_error(status, ret)", "_ => return decompress_error(TINFLStatus::Done, ret)",
     "goal returns-in_default-clause-status"),
    (BOUNDED, "input = &input[in_consumed..];", "input = &input[..input.len() - in_consumed];",
     "grind (lengths, drop-drop k.decompress-status.result.1"),
]


def machine(app):
    symbols = subprocess.check_output(["nm", "--defined-only", app], text=True)
    names = {line.split()[-1] for line in symbols.splitlines()}
    needed = {"dispatch::inflate", "miniz_oxide::inflate::bounded::decompress_to_vec_inner",
              "miniz_oxide::inflate::core::decompress_with_limit", "adler2::algo::impl-Adler32::compute"}
    if not needed <= names or any(n.startswith(("zlib_rs::", "libdeflater::")) for n in names):
        raise ValueError(("review checked LLD calls", needed - names))


def probes(app):
    requests, answers = zip(*cases.proposals())
    data, expected = b"".join(requests), b"".join(answers)
    compare(app, data, expected, "dispatch")
    print("dispatch", len(answers), "matched twice", Counter(expected), sha256(expected).hexdigest(), flush=True)


def exercise(work, programs, app, gdb):
    counts = Counter()
    log = sha256()
    pending = {}

    def samples():
        for case in cases.samples():
            yield cases.observation(case)
            yield case

    def matched(case, header, output):
        if case.op == cases.OBSERVE:
            pending[case.name.removesuffix("-observe")] = header, output
            return
        first, record = pending.pop(case.name)
        if header != first:
            raise ValueError((case.name, "changed diagnostic"))
        query, answer, calls, path, status = cases.checked(case, record, header, output)
        compare(app, query, answer, case.name)
        if gdb and case.name in trace.TRACE:
            trace.trace(work, gdb, programs["rattle_unproved"], app, case, (header, output),
                        query, answer, calls, path)
            counts["traces"] += 1
        for part in (case.name.encode(), query, answer):
            log.update(len(part).to_bytes(8, "little"))
            log.update(part)
        counts["cases"] += 1
        counts[("oversized", "native", "fast", "miniz")[path]] += 1
        counts["status_" + str(status)] += 1
        for step in calls:
            code = ("native", "fast", "miniz")[step.kind]
            counts[code + "_" + str(step.status)] += 1
        if path == cases.MINIZ:
            counts["retry"] += int(len(calls) > 1)
            counts["retry_nonzero"] += int(len(calls) > 1 and any(calls[1].out))
            counts["short"] += int(status == 4 and bool(header[0]))
            counts["error_bytes"] += int(status != 4) * len(calls[-1].out)
    shards.compare(work, programs, samples(), "lld-observed", callbacks=False, observed=matched)
    if (pending or counts["traces"] != (len(trace.TRACE) if gdb else 0) or
            not all(counts[k] for k in ("oversized", "native", "retry_nonzero", "short", "error_bytes",
                                        "fast_1", "fast_2", "fast_5", "miniz_0", "miniz_2", "miniz_3", "miniz_6"))):
        raise ValueError(("incomplete decoder exercise", counts))
    print("checked LLD comparison", json.dumps(counts, sort_keys=True), log.hexdigest(), flush=True)


def run(report, pool, gdb):
    labels, expected, code = compression.inputs(report)
    required, deps, _ = shard_pool_release.inputs(pool)
    for name, unit in expected.items():
        if labels[name] != deps[name] or unit != {k: required[name][k] for k in unit}:
            raise ValueError(("different miniz input", name))
    assets = (source.CASE, source.bfd.CASE, miniz_source.CASE)
    stamp = [tree_hash(p) for p in assets]
    with (tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="lld_proof_") as d,
          tempfile.TemporaryDirectory() as tests):
        root = Path(d)
        src = miniz_source.stage(root, labels)
        controls = miniz_library.rust_tests(Path(tests), src, expected)
        source.stage(root, src)
        before = tree_hash(root)
        app, harness = verify_pair(root, "lld", "miniz_oxide", machine, MUTATIONS)
        binary = verdict(app)
        miniz_library.upstream(controls, harness)
        probes(app)
        with shard_pool.clients(pool, augment=source.observe) as (work, programs, _):
            exercise(work, programs, app, gdb)
        if (verdict(app) != binary or tree_hash(root) != before or stamp != [tree_hash(p) for p in assets]
                or compression.inputs(report) != (labels, expected, code)):
            raise ValueError("changed checked LLD client or inputs")
    print("checked LLD choices and bounded miniz calls over observations", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("miniz", type=Path, help="release miniz_oxide probe")
    parser.add_argument("pool", type=Path, help="three-root compression reach")
    parser.add_argument("--gdb", type=Path, help="trace original and checked decoder choices and growth")
    args = parser.parse_args()
    run(args.miniz.resolve(strict=True), args.pool.resolve(strict=True), args.gdb)
