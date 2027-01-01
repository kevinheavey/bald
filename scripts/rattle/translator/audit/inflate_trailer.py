"""Check zlib-rs trailer transitions and compare full zlib and gzip release streams."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import tempfile

import adler_assembly
import adler_combine
import adler_vector_source as vector
import codec_check
import codec_verdict
import cpu
import inflate_check
import inflate_trailer_cases as cases
import inflate_trailer_source as source
import inflate_trailer_trace
from measure import digest
from research import bazel
from ruzstd_release import execute
from verified import WORKSPACE, package, tree_hash
import zlib_release as release
import zlib_stream

FULL = "loaded k.args.self.old.bit_reader.bytes.now"
COUNTS = "grind (last b below, lengths)"
MUTATIONS = [
    ("u32::from_be(q.to_le())", "q.to_le()", "goal returns-clause-swapped"),
    ("match self.bit_reader.need_bits(32)", "match self.bit_reader.need_bits(24)", "checksum-clause-cursor"),
    ("self.total.wrapping_add(self.writer.len())", "self.total.wrapping_add(self.writer.capacity())", FULL),
    ("adler32(self.checksum, self.writer.filled())", "adler32(1, self.writer.filled())", FULL),
    ("given_checksum != self.checksum", "given_checksum == self.checksum", FULL),
    ("self.mode = Mode::Bad;", "self.mode = Mode::Done;", FULL),
    ("incorrect data check", "incorrect length check", FULL),
    ("self.bit_reader.init_bits();\n        self.mode", "self.mode", FULL),
    ("let out_written = state.out_available -", "let out_written = state.writer.capacity() -", COUNTS),
    ("stream.total_in.wrapping_add(in_read as u64)", "stream.total_in.wrapping_add(0)", COUNTS),
    ("stream.adler = state.checksum as u32;", "stream.adler = 1;", "goal returns-clause-complete"),
    ("&state.writer.filled()[..out_written]", "state.writer.filled()", "grind (lengths, step)"),
    ("matches!(flush, InflateFlush::Finish)", "matches!(flush, InflateFlush::SyncFlush)", "goal returns-clause-pending"),
    ("state.bit_reader.update_slice(right);", "state.bit_reader.update_slice(left);", "continue_read bytes p"),
    ("bits_in_buffer() as i32 | 64", "bits_in_buffer() as i32 | 0", COUNTS),
]


def exercise(programs):
    stats = Counter()
    for name, items in (("splits", cases.layout()), ("history", cases.resumed()), ("zlib", cases.sizes()),
                        ("gzip", cases.sizes(True)), ("adler", cases.damaged()), ("crc_and_size", cases.damaged(True)),
                        ("bytewise", cases.drains()), ("bytewise_gzip", cases.drains(True))):
        request, answer, query, verdict, counts = cases.matrix(items)
        stats.update(counts)
        for variant, path in programs.items():
            data, expected = (query, verdict) if variant == "strict" else (request, answer)
            if not data:
                continue
            for _ in range(2):
                actual = execute(path, data)
                if actual != expected:
                    pos = next((i for i, p in enumerate(zip(actual, expected)) if p[0] != p[1]),
                               min(len(actual), len(expected)))
                    raise ValueError((name, variant, "byte", pos, actual[pos:pos + 32], expected[pos:pos + 32]))
        print(name, "twice", counts["sessions"], counts["divided"], sha256(answer).hexdigest(),
              sha256(verdict).hexdigest() if query else "raw only", flush=True)
    print(json.dumps(stats, sort_keys=True), flush=True)


def run(path, debugger=None):
    label, control = release.inputs(path)
    generated = package(label, "zlib_rs") / "src"
    flags, original = adler_combine.source()
    assets = (source.CASE, source.bits.CASE, source.writer.CASE, source.window.CASE,
              adler_assembly.CASE, vector.CASE, vector.scalar.ROOT / "adler")
    before = [tree_hash(p) for p in assets]
    check = bazel(label, check=False)
    if not check.returncode:
        raise ValueError("review newly available release proof")
    print(json.dumps(release.check_diagnostics(label, check.stderr), sort_keys=True), flush=True)
    with (tempfile.TemporaryDirectory() as d,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="trailer_proof_") as a,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="trailer_raw_") as b,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="trailer_client_") as c):
        work, root, guest, app = map(Path, (d, a, b, c))
        target = source.stage(root, control, label)
        inflate_check.instrument(guest / "zlib_rs", generated, source, guest=True)
        programs = inflate_check.controls(work, original, control, flags, source)
        stamp = [tree_hash(p) for p in (work, guest, root)]
        raw = cpu.translated(app, f"//{guest.name}/zlib_rs", inflate_check.driver(source), False)
        programs["raw_unproved"] = raw / "queries"
        zlib_stream.machine(programs["raw_unproved"])
        programs["strict"] = codec_check.verify(root, target, "check", "inflate_bits", MUTATIONS)
        codec_verdict.verdict(programs["strict"])
        adler_assembly.machine(programs["strict"])
        hashes = {name: digest(p) for name, p in programs.items()}
        print(json.dumps(hashes, sort_keys=True), flush=True)
        exercise(programs)
        if debugger:
            inflate_trailer_trace.trace(work, debugger, programs)
        if (stamp != [tree_hash(p) for p in (work, guest, root)] or before != [tree_hash(p) for p in assets]
                or release.inputs(path) != (label, control) or adler_combine.source() != (flags, original)
                or hashes != {name: digest(p) for name, p in programs.items()}):
            raise ValueError("trailer inputs or binaries changed")
    print("checked indexed zlib trailers and unproved zlib and gzip release behavior")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path, help="selected zlib-rs 0.6.9 Bald reach or release probe")
    parser.add_argument("--gdb", help="verify optimized checksum entry points, seeds, lengths and stripe groups")
    args = parser.parse_args()
    run(args.report.resolve(strict=True), args.gdb)
