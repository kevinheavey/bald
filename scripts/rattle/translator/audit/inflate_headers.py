"""Check the selected dynamic DEFLATE parser, including code-length RLE and resumptions."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import tempfile

import adler_combine
import codec_verdict
import cpu
import inflate_check
import inflate_header_cases as cases
import inflate_header_members as members
import inflate_header_source as source
import inflate_tables
from measure import digest
from research import bazel
from ruzstd_release import execute
from verified import WORKSPACE, package, tree_hash
import zlib_release as release
import zlib_stream

FILE = "inflate_bits/src/lib.rt"
RUN = "λ good enough."
END = "get_elem?-eq-get_or k.args.self.new.lens 0 {n = 256}"
EMPTY = "where it asks for `k.args.r.old.bits_used <"
PAD = "grind (lengths, default_tactic)"
MUTATIONS = [
    (FILE, "r.bits(width);", "r.bits(0);", "where it asks for `get_elem? k.args.table.now"),
    (FILE, "if here.bits <= r.bits_in_buffer()", "if here.bits < r.bits_in_buffer()", (EMPTY, EMPTY)),
    (FILE, "self.lens[self.have] = here.val;", "self.lens[self.have] = 0;", "inl literal ↦ grind"),
    (FILE, "if self.have == 0", "if self.have <= 1", "goal returns-then-have-le1-clause-read"),
    (FILE, "[..copy].fill(len);", "[..copy].fill(0);", "equal_copies _ _ previous.fill.ensures.value"),
    (FILE, "3 + self.bit_reader.bits(3)", "2 + self.bit_reader.bits(3)", (RUN, RUN, "inl few ↦ grind")),
    (FILE, "11 + self.bit_reader.bits(7)", "10 + self.bit_reader.bits(7)", (RUN, RUN, "inr many ↦ grind")),
    (FILE, "usize::from(here_bits) + 7", "usize::from(here_bits) + 6", "goal drop_bits-in_default-2-requires"),
    (FILE, "while self.have < self.nlen + self.ndist", "while self.have + 1 < self.nlen + self.ndist", (END, END)),
    (FILE, "Step::Short => return Step::Short", "Step::Short => return Step::More", "goal returns-in-Short-clause-status"),
    (FILE, "if self.lens[256] == 0", "if self.lens[255] == 0", (END, END)),
    (FILE, "invalid code -- missing end-of-block", "invalid code -- bad end-of-block", END),
    (FILE, "self.bit_reader.bits(5) as usize + 257", "self.bit_reader.bits(5) as usize + 258",
     "goal returns-then-ndist-gt30-clause-read"),
    (FILE, "self.ndist > 30", "self.ndist > 31", "goal returns-clause-success"),
    (FILE, "16, 17, 18, 0, 8, 7, 9, 6", "17, 16, 18, 0, 8, 7, 9, 6", (PAD, "default_tactic, pow-add 2 used 3")),
    (FILE, "self.bit_reader.bits(3) as u16", "self.bit_reader.bits(2) as u16", "low y b 3 grind, k.bits.ensures.low"),
    (FILE, "self.lens[usize::from(ORDER[self.have])] = 0", "self.lens[usize::from(ORDER[self.have])] = 1", PAD),
    (FILE, "here.val > 18", "here.val > 19", "grind (k.loop-i.invariant.1 j)"),
]


def machine(program):
    # The reader is inlined into the checked driver. The builder is
    # emitted separately, including canonical code bit reversal.
    for symbol, instructions in (
        ("inspect", (r"\bshlx\b", r"\bshrx\b")),
        ("inflate::inftrees::inflate_table", (r"\bshrx\b", r"\bbswap\b", "0x33333333", "0x55555555")),
    ):
        text = subprocess.check_output(
            ["objdump", "-d", "--no-show-raw-insn", "--disassemble=inflate_bits::" + symbol, program], text=True)
        for op in instructions:
            if not re.search(op, text):
                raise ValueError(("review optimized header reader", symbol, op))


def trace(gdb, work, programs):
    # Give the decoder one byte less than the header needs, then let it
    # finish the header before making any output space available.
    for item in (members.maximum(False), members.maximum(True), *members.invalid()):
        request, answer, _, _ = cases.one(item, item.state.used - 1, Counter())
        hits = int(not item.message)
        for name in ("rust_original", "rust_staged", "raw_unproved"):
            inflate_check.fast_entries(gdb, work, programs[name], request, answer, hits)
        print(item.name, "AVX2 entries", hits, flush=True)


def exercise(programs):
    stats = Counter()
    for name, group in (("maxima", (members.maximum(False), members.maximum(True))),
                        ("simple", members.simple()), ("invalid", members.invalid()),
                        ("repeats", members.runs()), ("alphabets", members.alphabets()),
                        ("compressor", members.generated())):
        request, answer, strict, checked, counts = cases.batch(group)
        stats.update(counts)
        for variant, path in programs.items():
            data, expected = (strict, checked) if variant == "strict" else (request, answer)
            for _ in range(2):
                actual = execute(path, data)
                if actual != expected:
                    i = next((i for i, pair in enumerate(zip(actual, expected)) if pair[0] != pair[1]),
                             min(len(actual), len(expected)))
                    raise ValueError((name, variant, "response byte", i, actual[i:i+32], expected[i:i+32]))
        print(name, counts["sessions"], "sessions matched twice", sha256(answer).hexdigest(),
              sha256(checked).hexdigest(), flush=True)
    print(json.dumps(stats, sort_keys=True), flush=True)


def run(report, gdb):
    label, control = release.inputs(report)
    generated = package(label, "zlib_rs") / "src"
    flags, original = adler_combine.source()
    assets = (source.CASE, source.ASSETS, source.bits.CASE)
    before = [tree_hash(p) for p in assets]
    check = bazel(label, check=False)
    if not check.returncode:
        raise ValueError("review newly available release proof")
    print(json.dumps(release.check_diagnostics(label, check.stderr), sort_keys=True), flush=True)
    with (tempfile.TemporaryDirectory() as d,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="header_proof_") as a,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="header_raw_") as b,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="header_client_") as c):
        work, root, guest, app = map(Path, (d, a, b, c))
        source.stage(root, control)
        inflate_check.instrument(guest / "zlib_rs", generated, source, guest=True)
        programs = inflate_check.controls(work, original, control, flags, source)
        stamp = [tree_hash(p) for p in (work, guest, root)]
        raw = cpu.translated(app, f"//{guest.name}/zlib_rs", inflate_check.driver(source), False)
        programs["raw_unproved"] = raw / "queries"
        zlib_stream.machine(programs["raw_unproved"])
        programs["strict"], tests = codec_verdict.verify_pair(root, "check", "inflate_bits", machine, MUTATIONS)
        binaries = dict(programs, harness=tests, suite=tests.with_name("inflate_bits.tests.test-list"))
        hashes = {name: digest(p) for name, p in binaries.items()}
        print(json.dumps(hashes, sort_keys=True), flush=True)
        inflate_tables.upstream(tests, "inflate_bits")
        exercise(programs)
        if gdb:
            trace(gdb, work, programs)
        if (stamp != [tree_hash(p) for p in (work, guest, root)] or before != [tree_hash(p) for p in assets]
                or release.inputs(report) != (label, control) or adler_combine.source() != (flags, original)
                or hashes != {name: digest(p) for name, p in binaries.items()}):
            raise ValueError("header inputs or binaries changed")
    print("checked dynamic header reads and unproved full Inflate behavior")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path, help="selected zlib-rs 0.6.9 Bald reach or release probe")
    parser.add_argument("--gdb", help="verify AVX2 entry for both maximum tables and absence on malformed headers")
    args = parser.parse_args()
    run(args.report.resolve(strict=True), args.gdb)
