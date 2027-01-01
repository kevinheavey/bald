"""Strict full-frame ruzstd projection using the validator's selected Zstd closure."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from codec_verdict import compare
import content_sum
import cpu
import dwarf_release as release
import dwarf_source
from measure import digest
import native_release
import ruzstd_bench as bench
import ruzstd_bits_frames as entropy
import ruzstd_bits_source as bits
import ruzstd_cases as records
import ruzstd_forward_source as forward
import ruzstd_execution_source as execution
import ruzstd_fse_frames as fse_frames
import ruzstd_fse_source as fse
import ruzstd_huffman_source as huffman
import ruzstd_literal_frames as literal_frames
import ruzstd_literal_streams as streams
import ruzstd_literals_source as literals
import ruzstd_measure as timing
import ruzstd_release as frames
import ruzstd_sequence_rows as rows
import ruzstd_sequences_source as sequences
import ruzstd_strict as strict
import ruzstd_steps as steps
import ruzstd_upstream as upstream
import ruzstd_weights as weights
from section_source import once
from verified import WORKSPACE, package, tree_hash

CASE = Path(__file__).with_suffix("")


def client():
    original = frames.client().decode()
    validator = dwarf_source.sources()["compression/codec"]
    header = "fn zstd(mut stream: &[u8], mut data: &mut [u8]) -> bool {"
    if validator.count(header) != 1:
        raise ValueError("review validator stream selection")
    marker = '            _ => panic!("unexpected test request"),'
    raw = once(original, marker, """            6 => steps(&mut output, n, data),
            7 | 8 => complete(&mut output, n, data, op == 7),
""" + marker)
    timing = Path(bench.__file__).with_suffix(".rs").read_text()
    timing = once(timing[timing.index("use std::hint"):], "use std::io::Read;\n", "")
    timing = once(timing, "fn main() {", "fn benchmark() {")
    raw = once(raw, "fn main() {", """fn main() {
    if std::env::args().nth(1).is_some() {
        return benchmark();
    }""")
    return "\n".join([raw, (CASE / "steps.rs").read_text(), validator[validator.index(header):], timing]).encode()


def controls(work, src, hash_library, needed, code):
    trial = work / "checked"
    shutil.copytree(src, trial)
    for name, text in zip(("ringbuffer", "decode_buffer"), strict.project(src / "decoding"), strict=True):
        (trial / ("decoding/" + name + ".rs")).write_text(text)
    sources = [("cargo", None, False), ("staged", src, False), ("rust_bytes", trial, True)]
    return compile_controls(work, sources, hash_library, needed, code)


def compile_controls(work, sources, hash_library, needed, code):
    """Use the validator's release flags and the matching hash library for each copy."""
    flags, _, libraries = native_release.build([release.ROOT_CRATE], ["ruzstd", "twox_hash"], expected=needed)
    stamp = {p: digest(p) for p in libraries}
    start = flags.index("--extern")
    ext, original, other, xx = flags[start:]
    if (flags[1] != "--edition=2024" or ext != other or not original.startswith("ruzstd=")
            or not xx.startswith("twox_hash=")):
        raise ValueError("unexpected Cargo release graph")

    projected_hash = content_sum.rust_projection(work, hash_library, flags[0])
    cfg = [arg for feature in frames.FEATURES for arg in ("--cfg", f'feature="{feature}"')]
    programs = {}
    for name, source, projected in sources:
        dep = f"twox_hash={projected_hash}" if projected else xx
        unit = original
        if source is not None:
            folder = work / (name + "_rlib")
            folder.mkdir()
            out = folder / "libruzstd.rlib"
            subprocess.run([flags[0], "--edition=2018", *flags[2:start], "--crate-name", "ruzstd",
                            "--crate-type", "rlib", "-Cembed-bitcode=yes", *cfg,
                            "--extern", dep, source / "lib.rs", "-o", out], check=True)
            unit = f"ruzstd={out}"
        path = work / name
        extra = ["--extern", f"twox_hash={projected_hash}", "-L", f"dependency={work}"] if projected else []
        subprocess.run([*flags[:start], "--extern", unit, *extra, "-", "-o", path],
                       input=code, check=True)
        programs[name] = path
    if stamp != {p: digest(p) for p in libraries}:
        raise ValueError("Cargo dependencies changed")
    return programs


def incremental(programs):
    request, expected, stats = steps.schedules()

    def validate(actual):
        if actual != expected:
            raise ValueError("Rust progress, checksum or plaintext differed from the independent model")
        return stats

    compare(programs, "decode_from_to", request, validate, stats["sessions"])


def exercise(programs):
    samples = list(records.cases())
    compare(programs, "frames", records.requests(samples), lambda data: records.validate(samples, data), len(samples))
    del samples
    incremental(programs)
    for title, fixtures in [("decode_all", steps.whole_frames), ("validator", steps.validate_requests)]:
        items = list(fixtures())
        compare(programs, title, steps.complete_requests(items),
                lambda data: steps.inspect_complete(items, data), len(items))


def run(report, *, tests=False, benchmark=False, gdb=None):
    inputs = [CASE, strict.claims.CASE, content_sum.CASE, bits.CASE, forward.CASE, fse.CASE,
              huffman.CASE, literals.CASE, streams.CASE, sequences.CASE, rows.CASE]
    original = [tree_hash(d) for d in inputs]
    labels, needed = release.select(report)
    code = client()
    strict.raw_proof(labels)
    with (tempfile.TemporaryDirectory() as a,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="ruzstd_frames_") as b,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="ruzstd_raw_") as c):
        work, root, raw = Path(a), Path(b), Path(c)
        strict.stage(root, labels, code)
        bits.install(root / "ruzstd")
        forward.install(root / "ruzstd")
        fse.install(root / "ruzstd")
        huffman.install(root / "ruzstd")
        literals.install(root / "ruzstd")
        streams.install(root / "ruzstd")
        sequences.install(root / "ruzstd")
        rows.install(root / "ruzstd")
        execution.install(root / "ruzstd")
        stamp = tree_hash(root)
        src = package(labels["ruzstd"], "ruzstd") / "src"
        programs = controls(work, src, root / "twox_hash", needed, code)
        programs["rattle_unproved"] = cpu.translated(raw, labels["ruzstd"], code, False) / "queries"
        raw_stamp = tree_hash(raw)
        programs["strict"], harness = strict.verify(root)
        hashes = {k: digest(p) for k, p in programs.items()}
        print(json.dumps(dict(binaries=hashes, client=sha256(code).hexdigest()), sort_keys=True), flush=True)
        exercise(programs)
        entropy.exercise(work, programs, gdb)
        fse_frames.exercise(work, programs, gdb)
        weights.exercise(programs)
        literal_frames.exercise(programs)
        if gdb:
            timing.trace(work, gdb, programs["strict"])
        if tests:
            suite = work / "suite"
            suite.mkdir()
            upstream.exercise(suite, harness, *upstream.baseline(suite))
        if benchmark:
            timing.throughput(work, programs)
        if (hashes != {k: digest(p) for k, p in programs.items()} or stamp != tree_hash(root)
                or tree_hash(raw) != raw_stamp or original != [tree_hash(d) for d in inputs]
                or client() != code or release.select(report) != (labels, needed)):
            raise ValueError("decoder experiment inputs changed")
    print("matched original Rust, staged Rust, projected Rust, raw Rattle and checked Rattle twice", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("probe", type=Path, help="bald-validate-compression release probe directory")
    parser.add_argument("--upstream", action="store_true", help="compare the 62 tests with the locked Rust dev graph")
    parser.add_argument("--gdb", help="trace reverse reads, copies, growth and checksum updates with this debugger")
    parser.add_argument("--bench", action="store_true", help="also measure real DWARF frame decodes")
    args = parser.parse_args()
    run(args.probe.resolve(strict=True), tests=args.upstream, benchmark=args.bench, gdb=args.gdb)
