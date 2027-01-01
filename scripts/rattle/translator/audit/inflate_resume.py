"""Compare State::dispatch across interrupted LEN, distance and match calls."""
import argparse
from pathlib import Path
import re

import inflate_check
import inflate_continue
import inflate_payload as payload
import inflate_payload_trace as loads
import inflate_resume_sessions as cases
import inflate_resume_source as source
import inflate_tables


MUTATIONS = [
    ("    (codes, root as u8)", "    (codes, 0)", "grind only (usable, k.deref_mut.ensures.after)"),
    ("assert!(lens[i] <= 15);", "assert!(lens[i] <= 16);", "k.loop-i.invariant j, get_elem?-eq-get_or"),
    ("assert!(lens.len() <= if dist { 32 } else { 288 });",
     "assert!(lens.len() <= if dist { 33 } else { 288 });", "goal returns,"),
    ("t.back += t.extra;", "t.back = t.extra;", "goal returns-clause-field,"),
    ("        t.was = value;", "        t.was = 0;", "goal returns-clause-next,"),
    ("        t.offset = value;", "        t.offset = 1;", "goal returns-clause-field,"),
    ("t.back += code.back;", "t.back = code.back;", "goal returns-clause-read,"),
    ("            t.extra = code.extra;", "            t.extra = 0;", "goal returns-clause-read,"),
    ("if code.pending { 6 } else { 7 }", "if code.pending { 5 } else { 7 }", "goal returns-clause-read,"),
    ("t.mode = 2;\n            t.rc = 2;\n            t.error = 2;",
     "t.mode = 2;\n            t.rc = 2;\n            t.error = 1;",
     "goal returns-clause-read,"),
    ("t.rc = if t.mode == 2 { 2 } else { 1 };", "t.rc = if t.mode == 2 { 2 } else { 0 };", "goal returns,"),
    ("status.back = seed.back;", "status.back = 0;", "where it asks for `0 ≡ k.args.seed.back`"),
    ("status.was = seed.was;", "status.was = 0;", "where it asks for `0 ≡ k.args.seed.was`"),
    ("let mut prior = seed;",
     "let mut prior = Status { mode: 0, rc: 0, error: 0, length: 0, offset: 0, was: 0, extra: 0, back: 0 };",
     "this `start_slow` lands at index `k.args.seed`"),
    ("assert!((bits as usize) < n);", "assert!((bits as usize) <= n);", "goal returns,"),
    ("assert!(t.length > 0 && t.length <= 258 && bits < 8);", "assert!(t.length <= 258 && bits < 8);",
     "where it asks for `check_resume-ensures-as-written"),
    ("t = resume_extra(r, t, false);", "t = resume_extra(r, t, true);",
     ("right after `Extension`, and the other has `true`", "goal resume_extra-t-requires,")),
    ("return resume_extra(r, t, true);", "return resume_extra(r, t, false);",
     ("right after `Extension`, and the other has `false`", "goal resume_extra-requires,")),
]


SWEEP = "inflate_bits::sweep"
AVX2 = "zlib_rs::inflate::inflate_fast_help_avx2"


def machine(program):
    dispatch = payload.instructions(program, "inflate_bits::dispatch", False)
    if "<" + SWEEP + ">" not in dispatch or "<inflate_bits::symbol>" not in dispatch:
        raise ValueError("review resumed dispatch")
    steps = payload.instructions(program, SWEEP, False)
    loads.loads(program, SWEEP, 3)
    # Here the fast writer calls its two optimized helpers out of line.
    for op in ("copy_match_help", "extend_from_window_help"):
        name, = set(re.findall(r"<(inflate_writer::impl-Writer::" + op + r"#[0-9a-f]+)>", steps))
        code = payload.instructions(program, name, False)
        if not re.search(r"\bvmovups\s+[^\n]*%ymm", code):
            raise ValueError(("review vector copy", name))
        steps += code
    payload.fast_code(steps)


def trace(gdb, work, programs, *, group=cases.group):
    thresholds = [0, 1, 0, 1, 0, 1, 1, 2, 0, 1, 1, 2] * 16
    for l, d, sessions, order in [
            ((), (), cases.probes(), [0, 1] * 2),
            (cases.DEEP_LIT, cases.DEEP_DIST, cases.wide_prefixes(), [0, 1] * 2 + [1] * 5),
            (cases.DEEP_LIT, cases.DEEP_DIST, cases.refills(), thresholds)]:
        request, reply, stats = group(l, d, sessions)
        if (stats["rounds"] != order.count(1) or stats["refill"] != order.count(2)
                or stats["fast"] != order.count(0) + sum(stats[f"bits_{i}"] for i in range(10, 15))):
            raise ValueError(("review deferred probes", stats))
        for name, path in programs.items():
            if name == "strict":
                # In sweep the distance refill precedes the loop refill
                # in the binary. Number the sites by their role.
                first, extra, step = loads.loads(path, SWEEP, 3)
                points = [first, step, extra]
            else:
                inflate_check.fast_entries(gdb, work, path, request, reply, stats["fast"])
                points = loads.loads(path, AVX2, 3)
            observed = loads.observe(gdb, work, path, points, request, reply)
            if observed != order:
                raise ValueError(("resume load sequence", name, observed, order))
        print("resumed fast entries", stats["fast"], "refill counts", [order.count(i) for i in range(3)], flush=True)


def exercise(programs):
    inflate_continue.exercise(programs, cases, "sessions")


def run(report, gdb):
    entry = source.entry
    base = entry.payload
    assets = (source.ASSETS, source.connect.CASE, source.connect.builder.CASE, entry.ASSETS,
              entry.CASE, base.bits.CASE, base.header.ASSETS,
              base.match.CASE, base.match.writer.CASE)
    changes = [("inflate_bits/src/lib.rt", *item) for item in MUTATIONS]
    with inflate_tables.decoder_clients(report, source, assets, machine, payload.raw_machine,
                                        changes) as (work, programs):
        exercise(programs)
        if gdb:
            trace(gdb, work, programs)
    print("matched complete and suspended dispatch calls")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path, help="selected zlib-rs 0.6.9 Bald reach or release probe")
    parser.add_argument("--gdb", help="compare pre-loop and in-loop refills after restart")
    args = parser.parse_args()
    run(args.report.resolve(strict=True), args.gdb)
