"""Check two-level DEFLATE payload decoding, partial reads and speculative refills."""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import chain
import json
from pathlib import Path
import re
import subprocess

import inflate_check
import inflate_payload_cases as cases
import inflate_payload_inputs as inputs
import inflate_payload_source as source
import inflate_tables
import inflate_sweep_inputs as series
import inflate_payload_trace
from ruzstd_release import execute

FILE = "inflate_bits/src/lib.rt"
HIGH = "grind (extended_width a.op grind grind, mod-lt"
SUM = "grind (jumps x first.back second.back)"
STATUS = "goal returns-clause-status"
MUTATIONS = [
    (FILE, "!dist && c.val <= 255", "!dist && c.val <= 256", "goal returns-then-op-eq0"),
    (FILE, " || d.val != c.val", "", "goal loop-j-preserved"),
    (FILE, "width + c.op as usize > 15", "width + c.op as usize > 16", "goal loop-i-preserved"),
    (FILE, "bits >> skip", "bits >> width", ("grind (limit (a + w) 15 grind", "goal entry-requires")),
    (FILE, "if skip + here.bits <=", "if skip + here.bits <",
     ("grind (prefix_bound xs p b h 1 valid clean grind", "goal returns-then-is_err-clause-short")),
    (FILE, "r.drop_bits(last.bits);", "r.drop_bits(0);", "grind (pow-add 2 last d, div-div-eq-div-mul"),
    (FILE, "} else if !dist && op & 32 != 0", "} else if !dist && op & 16 != 0",
     "action-returns k = grind (extra_mask"),
    (FILE, "(1u64 << width) - 1", "(1u64 << width) - 2",
     ("grind (bit_and-two-pow-sub-one w h", "goal sub-mask-allowed")),
    (FILE, "here.val + r.bits(op as usize) as u16", "here.val + r.bits(0) as u16",
     "get_elem? k.args.table.now (k.args.here.val + k.args.r.old.bit_buffer %"),
    (FILE, "let op = op & 15;", "let op = op & 7;", (HIGH, HIGH, "extended-drop_bits-requires k = grind")),
    (FILE, "r.drop_bits(op);", "r.drop_bits(0);", "goal returns-clause-reader"),
    (FILE, "if bits >= width", "if bits + 1 >= width", "grind (kept a.bit_buffer (word a.bytes.now a.ptr)"),
    (FILE, "if r.bits_in_buffer() < 15 + 13", "if r.bits_in_buffer() < 15 + 12",
     ("grind (refilled a.bytes.now x a.ptr", "goal returns-clause-room")),
    (FILE, "            writer.push(here.val as u8);\n            r.drop_bits(here.bits);",
     "            writer.push(0);\n            r.drop_bits(here.bits);", "goal returns-clause-emitted"),
    (FILE, "!dist && here.op & 32 != 0", "!dist && here.op & 16 != 0", "slow_kind-returns k = grind (slow_masks"),
    (FILE, "value += r.bits(extra)", "value += r.bits(0)", "grind (residual xs r.ptr b h n grind)"),
    (FILE, "kind, value, extra, back, pending: true", "kind, value, extra, back, pending: false",
     "goal returns-else-add_bits-clause-found"),
    (FILE, "t.back = usize::MAX", "t.back = 0", STATUS),
    (FILE, "t.back += second.back", "t.back = second.back", (SUM, STATUS)),
    (FILE, "if second.pending { 6 } else { 7 }", "if second.pending { 7 } else { 6 }", (SUM, STATUS)),
    (FILE, "Action::Literal => w.push(batch.value as u8)", "Action::Literal => w.push(0)", STATUS),
    (FILE, "t.error = 3", "t.error = 2", STATUS),
    (FILE, "if remaining >= 15 &&", "if remaining > 15 &&", "goal returns-clause-bounds"),
    (FILE, "w.remaining() >= 260", "w.remaining() > 260", "goal returns-clause-bounds"),
    (FILE, "let remaining = r.bytes_remaining_including_buffer();", "let remaining = r.bytes_remaining();",
     "goal returns-clause-bounds"),
    (FILE, "fast::<32>(w, window, size, next, have, distance", "fast::<32>(w, window, size, next, 0, distance",
     "goal fast-outcome-requires"),
    (FILE, "let first = batch.first;", "let first = batch.bits;", "goal returns-clause-room"),
]


def instructions(path, name, raw):
    section = ["-j", ".rattle.text"] if raw else []
    return subprocess.check_output(
        ["objdump", "-d", *section, "--disassemble=" + name, path], text=True)


def fast_code(text):
    for pattern in (r"\bshlx\s+%\w+,(?:0x0)?\(%r", r"\bshrx\s", r"\bxor\s+\$0x3f,",
                    r"\bor\s+\$0x38,", r"\bvmovups\s+[^\n]*%ymm"):
        if not re.search(pattern, text):
            raise ValueError(("review optimized fast reader or writer", pattern))


def raw_machine(program):
    fast_code(instructions(program, "zlib_rs::inflate::inflate_fast_help_avx2", True))


def machine(program):
    fast_code("".join(instructions(program, "inflate_bits::" + method, False)
                      for method in ("step", "write_batch")))
    code = instructions(program, "inflate_bits::symbol", False)
    if not all(re.search(pattern, code) for pattern in (r"\bshlx\s", r"\bshrx\s")):
        raise ValueError("review checked slow path")


def trace(gdb, work, programs):
    for fast in (True, False):
        jobs = [job for job in inputs.edges() if bool(job.room) == fast]
        # Sample each of the eight prime counts, separately confirming
        # that the same data with no room never enters the fast loop.
        sample = [next(job for job in jobs if job.initial == i) for i in range(8)]
        wire = inputs.token(inputs.DEEP_LIT, inputs.DEEP_DIST, (65, 66), 284, 31, 29, 8191)
        match = inputs.token(inputs.DEEP_LIT, inputs.DEEP_DIST, (), 284, 31, 29, 8191)
        for i in range(8):
            if fast:
                sample.extend(wire.case(i, history=n) for n in (32765, 32766))
            else:
                sample.append(wire.case(i, room=0))
                sample.extend(match.cuts(i))
        request, expected, counts = cases.group(inputs.DEEP_LIT, inputs.DEEP_DIST, sample)
        if counts["fast"] != len(sample) * int(fast):
            raise ValueError("incorrect admission")
        for name in ("rust_original", "rust_staged", "raw_unproved"):
            inflate_check.fast_entries(gdb, work, programs[name], request, expected, counts["fast"])
        print(len(sample), "calls, AVX2 entries per raw build", counts["fast"], flush=True)


def exercise(programs):
    stats = Counter()
    for name, l, d, jobs in chain(inputs.groups(), series.groups()):
        request, expected, counts = cases.group(l, d, jobs)
        stats.update(counts)
        for variant, path in programs.items():
            for _ in range(2):
                got = execute(path, request)
                if got != expected:
                    i = next((i for i, pair in enumerate(zip(got, expected)) if pair[0] != pair[1]),
                             min(len(got), len(expected)))
                    raise ValueError((name, variant, "response byte", i, got[i:i+32], expected[i:i+32]))
        print(name, counts["fast"], "fast,", counts["slow"], "slow matched twice",
              sha256(request).hexdigest(), sha256(expected).hexdigest(), flush=True)
    print(json.dumps(stats, sort_keys=True), flush=True)


def run(report, gdb):
    assets = (source.CASE, source.bits.CASE, source.header.ASSETS, source.match.CASE, source.match.writer.CASE)
    with inflate_tables.decoder_clients(report, source, assets, machine, raw_machine, MUTATIONS) as (work, programs):
        exercise(programs)
        if gdb:
            trace(gdb, work, programs)
            inflate_payload_trace.trace(gdb, work, programs)
    print("checked payload walks and raw unproved calls to inflate_fast_help and len_and_friends")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path, help="selected zlib-rs 0.6.9 Bald reach or release probe")
    parser.add_argument("--gdb", help="check AVX2 dispatch on the raw binaries")
    args = parser.parse_args()
    run(args.report.resolve(strict=True), args.gdb)
