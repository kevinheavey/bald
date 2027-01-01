"""Check the selected Inflate table builder, lookup safety and an independent prefix-space bound."""
import argparse
from collections import Counter
from contextlib import contextmanager
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import tempfile

import adler_combine
import codec_verdict
import cpu
import inflate_builder_source as builder
import inflate_check
import inflate_table_cases as cases
import inflate_tables_source as source
from measure import digest
from research import bazel
from ruzstd_release import execute
from verified import WORKSPACE, package, tree_hash
import zlib_release as release

ESTIMATE = "inflate_budget/src/lib.rt"
LARGE = "grind (a 9 omega, a 10 omega, a 11 omega, a 12 omega, a 13 omega, a 14 omega)"
COUNT = "k.loop-i.invariant.1.1 j pos le, frequency xs j i"
TREES = "inflate_tables/src/inflate/inftrees.rt"
BUILT = "grind only (done, k.end-work, k.end-table)"
SINGLETON = "grind only (k.if-huff-ne0.branch, leftover, final, extra)"
LINK = "grind only (mask, mask_law, small_base, old.0, test.0, scale, q.4, range.2,"
REMAINDER = "λ remaining. grind only (k.not-then-left-gt0.branch, unused, remaining)"
STRIDE = "grind only (k.incr.is, size, power, one-mul, k.wide_words.address_space)"
MUTATIONS = [
    (ESTIMATE, "(a + 1) / 2 * 2", "a / 2 * 2", "goal returns-clause-exact"),
    (ESTIMATE, "(e + 31) / 32 * 32", "(e + 31) / 32 * 16", "goal returns-clause-exact"),
    (ESTIMATE, "let left = 2 * slots[i];", "let left = 3 * slots[i];", "let before : k.left.result ≡ 2 * nodes h i"),
    (ESTIMATE, "if high <= 1 {", "if high <= 2 {", "goal returns-then-high-le2-clause-complete"),
    (ESTIMATE, "return 1 << high;\n        }\n        1024", "return 1 << 10;\n        }\n        1024",
     "goal returns-then-high-le10-clause-complete"),
    (ESTIMATE, "1024 + extent(slots[10]", "1023 + extent(slots[10]", LARGE),
    (ESTIMATE, "512 + extent(slots[9]", "512 + extent(slots[8]", LARGE),
    (ESTIMATE, "count[len as usize] += 1;", "count[len as usize] += 2;",
     (COUNT, "grind (lengths, elements, k.loop-i.invariant.3 j le)")),
    (ESTIMATE, "if len > 0 {", "if len > 1 {", COUNT),
    (TREES, "        table[1] = code;", "        table[0] = code;", BUILT),
    (TREES, "None => return InflateTable::InvalidCode,", "None => return InflateTable::EnoughIsNotEnough,",
     BUILT),
    (TREES, "if left > 0 && (matches!(codetype, CodeType::Codes)",
     "if left > 0 && (matches!(codetype, CodeType::Lens)",
     (REMAINDER,) * 3 + ("inl (grind only (codes, k.matches!match-codetype.branch))",)),
    (TREES, "work[offset as usize] = sym as u16;", "work[offset as usize] = 0;",
     "grind only (placed.work-is, index, cell, hit.2, small, get_or-set_same buf"),
    (TREES, "op: 0b01100000,", "op: 0b00100000,",
     "grind only (chosen, end, lower lens, k.if-work-match_.branch)"),
    (TREES, "                val: work[sym],", "                val: 0,",
     ("grind only (chosen, small, index, k.if-work-match_.branch)",
      "grind only (chosen, raw, lower lens, k.if-work-match_.branch)")),
    (TREES, "let incr = 1 << (len - drop_);", "let incr = 2 << (len - drop_);",
     ("grind only (k.incr.is, k.fill.is, k.wide_words.address_space, size, step, one-mul)",) * 2
     + (STRIDE,) * 4),
    (TREES, "0x80000000u32 >>", "0x40000000u32 >>",
     ("grind only (k.wrapping_add-reversed_huff.ensures)",) * 7),
    (TREES, " && used > ENOUGH_LENS {\n        return InflateTable::EnoughIsNotEnough;",
     " && used > ENOUGH_LENS {\n        return InflateTable::InvalidCode;",
     BUILT),
    (TREES, " && used > ENOUGH_DISTS {\n                return InflateTable::EnoughIsNotEnough;",
     " && used > ENOUGH_DISTS {\n                return InflateTable::InvalidCode;",
     BUILT),
    (TREES, "                val: next as u16,", "                val: 0,", LINK),
    (TREES, "                bits: root as u8,", "                bits: curr as u8,", LINK),
    (TREES, "    InflateTable::Success { root, used }\n}", "    InflateTable::Success { root, used: 0 }\n}",
     BUILT),
    (TREES, "            bits: (len - drop_) as u8,\n            val: 0,\n        };",
     "            bits: 0,\n            val: 0,\n        };",
     SINGLETON),
    (TREES, "// incomplete set\n        return InflateTable::InvalidCode;",
     "// incomplete set\n        return InflateTable::EnoughIsNotEnough;",
     BUILT),
    (TREES, "table[next..][huff] = here;", "table[next..][0] = here;", SINGLETON),
]


def machine(program):
    text = subprocess.check_output(
        ["objdump", "-d", "--no-show-raw-insn", "--disassemble=inflate_tables::inflate::inspect", program],
        text=True)
    # reverse_bits on canonical words in the inlined builder.
    for op in (r"\bshrx\b", r"\bbswap\b", "0x33333333", "0x55555555"):
        if not re.search(op, text):
            raise ValueError(("review optimized table builder", op))


def upstream(harness, library="inflate_tables"):
    suite = harness.with_name(library + ".tests.test-list")
    rows = [row.split() for row in suite.read_text().splitlines()]
    names = {"not_enough_errors", "generate_fixed_length_table", "generate_fixed_distance_table"}
    if (len({key for key, _ in rows}) != len(rows)
            or {name.removeprefix(library + "::inflate::inftrees::test::") for _, name in rows} != names
            or len(rows) != len(names)):
        raise ValueError("changed table test list")
    for _ in range(2):
        for key, name in rows:
            result = subprocess.run([harness, key], capture_output=True, timeout=60)
            if result.returncode != 50 or result.stderr or result.stdout:
                raise ValueError(("table test failed", name, result.returncode, result.stderr[:200]))
    print("three checked upstream table tests passed twice", flush=True)


@contextmanager
def decoder_clients(report, projection, assets, instructions, raw_instructions, mutations):
    """Use the same checked reader, original table tests and raw controls for headers and payloads."""
    label, control = release.inputs(report)
    generated = package(label, "zlib_rs") / "src"
    flags, original = adler_combine.source()
    name = projection.CASE.name
    before = [tree_hash(p) for p in assets]
    check = bazel(label, check=False)
    if not check.returncode:
        raise ValueError("review newly available release proof")
    print(json.dumps(release.check_diagnostics(label, check.stderr), sort_keys=True), flush=True)
    with (tempfile.TemporaryDirectory() as d,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix=name + "_proof_") as a,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix=name + "_raw_") as b,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix=name + "_client_") as c):
        work, root, guest, app = map(Path, (d, a, b, c))
        projection.stage(root, control)
        inflate_check.instrument(guest / "zlib_rs", generated, projection, guest=True)
        programs = inflate_check.controls(work, original, control, flags, projection)
        stamp = [tree_hash(p) for p in (work, guest, root)]
        raw = cpu.translated(app, f"//{guest.name}/zlib_rs", inflate_check.driver(projection), False)
        programs["raw_unproved"] = raw / "queries"
        raw_instructions(programs["raw_unproved"])
        programs["strict"], tests = codec_verdict.verify_pair(root, "check", "inflate_bits", instructions, mutations)
        binaries = dict(programs, harness=tests, suite=tests.with_name("inflate_bits.tests.test-list"))
        hashes = {name: digest(p) for name, p in binaries.items()}
        print(json.dumps(hashes, sort_keys=True), flush=True)
        upstream(tests, "inflate_bits")
        yield work, programs
        if (stamp != [tree_hash(p) for p in (work, guest, root)] or before != [tree_hash(p) for p in assets]
                or release.inputs(report) != (label, control) or adler_combine.source() != (flags, original)
                or hashes != {name: digest(p) for name, p in binaries.items()}):
            raise ValueError("decoder inputs or binaries changed")


def exercise(programs):
    counts = Counter()
    for generate in (cases.boundaries, cases.metadata, cases.smaller_roots, cases.trees, cases.members):
        request, expected, stats = cases.batch(generate())
        if not stats["cases"]:
            raise ValueError(("empty codebook suite", generate.__name__))
        counts.update(stats)
        for name, path in programs.items():
            for _ in range(2):
                actual = execute(path, request)
                if actual != expected:
                    pos = next((i for i, p in enumerate(zip(actual, expected)) if p[0] != p[1]),
                               min(len(actual), len(expected)))
                    raise ValueError((generate.__name__, name, "byte", pos, actual[pos:pos+32], expected[pos:pos+32]))
        print(generate.__name__, stats["cases"], "tables twice", sha256(expected).hexdigest(), flush=True)
    print(json.dumps(counts, sort_keys=True), flush=True)


def run(report):
    label, control = release.inputs(report)
    generated = package(label, "zlib_rs") / "src"
    flags, original = adler_combine.source()
    assets = (source.CASE, source.BUDGET, builder.CASE, builder.payload.CASE)
    before = [tree_hash(p) for p in assets]
    with (tempfile.TemporaryDirectory() as d,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="trees_proof_") as a,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="trees_raw_") as b,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="trees_client_") as c):
        work, root, guest, app = map(Path, (d, a, b, c))
        builder.resolution(work, control)
        builder.stage(root, control)
        inflate_check.instrument(guest / "zlib_rs", generated, source, guest=True)
        programs = inflate_check.controls(work, original, control, flags, source)
        stamp = [tree_hash(p) for p in (work, guest, root)]
        raw = cpu.translated(app, f"//{guest.name}/zlib_rs", inflate_check.driver(source), False)
        programs["raw_unproved"] = raw / "queries"
        programs["strict"], tests = codec_verdict.verify_pair(root, "tables", "inflate_tables", machine, MUTATIONS)
        binaries = dict(programs, harness=tests, suite=tests.with_name("inflate_tables.tests.test-list"))
        hashes = {name: digest(p) for name, p in binaries.items()}
        print(json.dumps(hashes, sort_keys=True), flush=True)
        upstream(tests)
        exercise(programs)
        if (stamp != [tree_hash(p) for p in (work, guest, root)]
                or before != [tree_hash(p) for p in assets]
                or release.inputs(report) != (label, control) or adler_combine.source() != (flags, original)
                or hashes != {name: digest(p) for name, p in binaries.items()}):
            raise ValueError("table inputs or binaries changed")
    print("matched zlib-rs table contents, sorted symbols, errors and checked size estimates")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path, help="selected zlib-rs 0.6.9 Bald reach or release probe")
    args = parser.parse_args()
    run(args.report.resolve(strict=True))
