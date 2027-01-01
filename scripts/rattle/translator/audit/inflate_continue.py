"""Prove zlib-rs LEN dispatch and compare both fast and slow progress on one call."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re

import codec_verdict
import inflate_check
import inflate_continue_cases as cases
import inflate_continue_source as source
import inflate_payload as payload
import inflate_payload_trace
import inflate_tables
from miniz_trace import observe

MUTATIONS = [
    ("t.length = old.length;", "t.length = old.offset;", "goal returns,"),
    ("if t.mode < 6 {", "if t.mode < 5 {", "goal returns,"),
    ("if t.mode < 5 && t.error != 2 {", "if t.mode < 5 {", "goal returns,"),
    ("if t.mode < 4 && t.error != 2 {", "if t.mode < 4 {", "goal returns,"),
    ("w.push(t.length as u8);", "w.push(0);", "goal returns-then-mode-eq3-clause-output,"),
    ("copy_slow::<32>(w, window, size, next, have, t.offset, t.length)",
     "copy_slow::<32>(w, window, size, next, have, 1, t.length)",
     "goal returns-in-Done-clause-output,"),
    ("Exit::Short(n) => t.length = n,", "Exit::Short(n) => t.length = 0,", "goal returns-clause-output,"),
    ("t.rc = 2;\n                t.error = 3;",
     "t.rc = 0;\n                t.error = 3;",
     "goal returns-clause-output,"),
    ("t.length = 0;\n                return (t, true);",
     "t.length = 1;\n                return (t, true);",
     "goal returns-in-Done-clause-output,"),
    ("prior = state;",
     "prior = Status { mode: 0, rc: 0, error: 0, length: 0, offset: 0, was: 0, extra: 0, back: 0 };",
     "emit_slow prev.r k.borrow-slow_token.new prev.w k.borrow-slow_token-2.new prev.prior"),
    ("w.remaining() >= 260 {\n        let (mut status, _) = sweep",
     "w.remaining() >= 261 {\n        let (mut status, _) = sweep",
     "| inr short ↦ just_slow c z u (grind (default_tactic)) (grind (default_tactic))"),
    ("r.bytes_remaining() >= 15 && w.remaining() >= 260 {",
     "r.bytes_remaining() >= 15 && w.remaining() >= 260 && r.bytes_remaining() >= 16 {",
     "| inr short ↦ just_slow c z u (grind (default_tactic)) (grind (default_tactic))"),
    ("let v = carry(old, t);", "let v = t;", "goal returns-clause-effect,"),
]


def machine(program):
    # Here the optimizer inlines the whole fast step into payload.
    code = payload.instructions(program, "inflate_bits::payload", False)
    payload.fast_code(code)
    inflate_payload_trace.loads(program, "inflate_bits::payload", 3)
    slow = payload.instructions(program, "inflate_bits::symbol", False)
    if not all(re.search(pattern, slow) for pattern in (r"\bshlx\s", r"\bshrx\s")):
        raise ValueError("review optimized slow symbol")


def trace(gdb, work, programs):
    for l, d, jobs, outcomes in [
            ((), (), cases.probes(), (8, 24, 0)),
            (cases.DEEP_LIT, cases.DEEP_DIST, cases.sweeps.thresholds(), (64, 0, 32))]:
        paths(gdb, work, programs, l, d, list(jobs), outcomes)


def paths(gdb, work, programs, l, d, sample, outcomes):
    request, expected, counts = cases.group(l, d, sample)
    if (counts["fast_to_slow"], counts["slow_only"], counts["refill"]) != outcomes:
        raise ValueError(("review dispatch probes", counts))
    for name in ("rust_original", "rust_staged", "raw_unproved"):
        inflate_check.fast_entries(gdb, work, programs[name], request, expected, counts["fast"])
    order = []
    for job in sample:
        _, _, observed = cases.group(l, d, [job])
        order.extend(["initial"] * observed["fast"])
        order.extend(["round"] * observed["rounds"])
        # Only the second round of the paired matches needs the
        # distance refill. The handover to slow symbols comes last.
        order.extend(["distance"] * observed["refill"])
        order.extend(["symbol"] * observed["symbols"])
    # The second SHLX site in address order handles long distances.
    labels = ("initial", "distance", "round")
    sites = inflate_payload_trace.loads(programs["strict"], "inflate_bits::payload", 3)
    offsets = dict(zip(labels, [pc for _, pc in sites], strict=True))
    targets = {label: ("inflate_bits::payload", ()) for label in labels}
    targets["symbol"] = ("inflate_bits::symbol", ())
    hits, answer = observe(work, programs["strict"], gdb, request, targets, offsets=offsets)
    if answer != expected or hits != order:
        raise ValueError(("different dispatch", Counter(hits), Counter(order)))
    print("AVX2 entries per raw build", counts["fast"], "checked calls", Counter(order), flush=True)


def exercise(programs, corpus=cases, count="cases"):
    stats = Counter()
    for name, l, d, jobs in corpus.groups():
        request, expected, counts = corpus.group(l, d, jobs)
        stats.update(counts)

        def check(answer):
            if answer != expected:
                i = next((i for i, (x, y) in enumerate(zip(answer, expected)) if x != y),
                         min(len(answer), len(expected)))
                raise ValueError((name, "response byte", i, answer[i:i + 32], expected[i:i + 32]))
            return counts

        codec_verdict.compare(programs, name, request, check, counts[count])
    print(json.dumps(stats, sort_keys=True), flush=True)


def run(report, gdb):
    base = source.payload
    assets = (source.ASSETS, source.CASE, base.bits.CASE, base.header.ASSETS, base.match.CASE, base.match.writer.CASE)
    changes = [("inflate_bits/src/lib.rt", *item) for item in MUTATIONS]
    with inflate_tables.decoder_clients(report, source, assets, machine, payload.raw_machine,
                                        changes) as (work, programs):
        exercise(programs)
        if gdb:
            trace(gdb, work, programs)
    print("checked dispatch and raw unproved calls to len_and_friends")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path, help="selected zlib-rs 0.6.9 Bald reach or release probe")
    parser.add_argument("--gdb", help="observe optimized dispatch across the two thresholds")
    args = parser.parse_args()
    run(args.report.resolve(strict=True), args.gdb)
