"""Check the selected AVX2 Adler path against reference Rust and the strict packed client."""
import argparse
import json
import os
from pathlib import Path
from random import Random
import re
from statistics import median
import subprocess
import tempfile

import adler_combine
import adler_vector_cases as cases
import adler_vector_source as source
import measure
from measure import digest
from research import bazel, failures
from section_source import once
from verified import WORKSPACE, tree_hash
import zlib_release as release
from zlib_stream import machine

CALL = "adler::packed::adler32_avx2_help(seed, data)"
PUBLIC = "zlib_rs::adler32::adler32(seed, data)"


def controls(work, flags, src):
    code = (source.CASE / "client.rs").read_text()
    control = once(code, CALL, "unsafe { packed::adler32_avx2_help(seed, data) }")
    cargo = once(code, CALL, PUBLIC)
    programs = {}
    for name, raw in [("cargo", cargo), ("rust_split", source.rust_source(src) + control)]:
        # Both Rust controls must actually select the same fast path.
        raw = once(raw, "fn main() {", """fn main() {
    assert!(is_x86_feature_detected!("avx2") && is_x86_feature_detected!("bmi1")
            && is_x86_feature_detected!("bmi2"));""")
        path = work / name
        subprocess.run([*flags, "--cap-lints=allow", "-", "-o", path], input=raw.encode(), check=True)
        programs[name] = path
    return programs, cargo.encode()


def verify(root, packed):
    label = f"//{root.name}/vectorcheck"
    app = WORKSPACE / "bazel-bin" / root.name / "vectorcheck/vectorcheck"
    stamp = tree_hash(root)

    def strict():
        run = bazel(label, check=False)
        if (run.returncode or tree_hash(root) != stamp or not app.with_suffix(".verdict").is_file()
                or app.with_suffix(".unproved").exists() or digest(app.with_suffix(".verdict")) != digest(app)):
            raise RuntimeError(run.stderr)
        return digest(app)

    good = strict()
    body = subprocess.check_output(["objdump", "-d", "--no-show-raw-insn",
                                    "--disassemble=adler::packed::adler32_avx2_help", app], text=True)
    for op in ("vpaddd", "vpaddsw", "vpmullw", "vpmulld", "vpsrlq", "vpsrad", "vpslld"):
        if not re.search(r"\b" + op + r"\s+[^\n]*%ymm", body):
            raise ValueError(("missing packed instruction in strict kernel", op))
    print("strict packed Adler executable and verdict", good, flush=True)

    original = packed.read_text()
    for old, bad, symptom in [
        ("32, 31, 30, 29", "31, 32, 30, 29", "weights 0"),
        ("_mm256_slli_epi32(vs3, 5)", "_mm256_slli_epi32(vs3, 4)", "returns-clause-sums"),
        ("_mm256_add_epi32(vs3, vs1_0)", "_mm256_add_epi32(vs3, vs1)", "prev_next"),
        ("vs1 = _mm256_add_epi32(vs1, vs1_sad)", "vs1 = _mm256_add_epi32(vs1, vs1)", "same_a"),
        ("u32x8::splat(7)", "u32x8::splat(15)", "in_bounds"),
        ("hsum256(vs2) % BASE", "hsum256(vs2) & 65535", "returns-clause-bounded"),
        ("chunks(NMAX as usize / 32)", "chunks(NMAX as usize / 32 + 1)", "low, high, join"),
    ]:
        try:
            packed.write_text(once(original, old, bad))
            wrong = bazel(label, check=False)
        finally:
            packed.write_text(original)
        errors = failures(wrong.stderr) if wrong.returncode else {}
        if (f"//{root.name}/adler:adler" not in errors or symptom not in wrong.stderr
                or "compiler bug:" in wrong.stderr or "nothing named" in wrong.stderr):
            raise RuntimeError(("expected a proof failure", old, wrong.stderr[:2400]))
        print("proof rejected", bad, flush=True)
    if strict() != good:
        raise ValueError("strict packed client changed after restoration")
    return app


def execute(work, programs):
    requests, expected = cases.data(cases.samples())
    print(json.dumps(cases.identity(requests, expected), sort_keys=True), flush=True)
    for name, program in programs.items():
        for _ in range(2):
            with tempfile.TemporaryDirectory(dir=work) as d:
                path = Path(d)
                (path / "requests.bin").write_bytes(requests)
                result = subprocess.run([program], cwd=path, capture_output=True, timeout=90)
                if (result.returncode or result.stdout or result.stderr or (path / "requests.bin").read_bytes() != requests
                        or {p.name for p in path.iterdir()} != {"requests.bin", "answers.bin"}):
                    raise ValueError(("unexpected Adler process", name, result.returncode, result.stderr[:200]))
                cases.validate((path / "answers.bin").read_bytes(), expected)
        print(name, "matched twice", flush=True)


def time_case(work, programs, monitor, length, repetitions):
    requests, expected = cases.data([(1, Random(1771).randbytes(length), 13, repetitions)])
    folder = work / "timing"
    folder.mkdir(exist_ok=True)
    (folder / "requests.bin").write_bytes(requests)
    trials = {name: [] for name in programs}
    names = list(programs)
    prior = os.sched_getaffinity(0)
    cpu = min(prior)
    os.sched_setaffinity(0, [cpu])
    try:
        for i in range(-1, 2 * len(names)):
            offset = i % len(names)
            order = names[offset:] + names[:offset]
            if i // len(names) % 2:
                order.reverse()
            for name in order:
                result, row = measure.sample(monitor, [programs[name]], cwd=folder, env=None)
                if (result.returncode or result.stdout or result.stderr or row["peak_kib"] <= 0 or row["wall_ns"] <= 0
                        or (folder / "requests.bin").read_bytes() != requests):
                    raise ValueError(("timed process", name, result, row))
                answer = folder / "answers.bin"
                cases.validate(answer.read_bytes(), expected)
                answer.unlink()
                if i >= 0:
                    trials[name].append(row)
    finally:
        os.sched_setaffinity(0, prior)
    total = length * repetitions
    estimates = {}
    for name, rows in trials.items():
        elapsed = median(r["wall_ns"] for r in rows)
        estimates[name] = dict(mib_s=round(total * 1e9 / (1 << 20) / elapsed, 2),
                               cpu_ms=round(median(r["cpu_ns"] for r in rows) / 1e6, 3),
                               wall_ms=round(elapsed / 1e6, 3), max_peak_kib=max(r["peak_kib"] for r in rows))
    print(json.dumps(dict(bytes=total, size=length, count=repetitions, cpu=cpu,
                          median=estimates, trials=trials), sort_keys=True), flush=True)


def run(report, bench=False):
    label, control = release.inputs(report)
    flags, src = adler_combine.source()
    if (control / "adler32/avx2.rs").read_bytes() != (src / "adler32/avx2.rs").read_bytes():
        raise ValueError("source differs from the selected release")
    before = tree_hash(source.CASE)
    with (tempfile.TemporaryDirectory() as d, tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="packed_") as a,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="dynamic_") as b):
        work, root, raw = Path(d), Path(a), Path(b)
        packed = source.stage(root, src, label)
        stamp = tree_hash(root)
        programs, original = controls(work, flags, src)
        programs["strict_rattle"] = verify(root, packed)
        programs["automatic_unproved"] = release.runtime(raw, "dynamic", original, [label], [label])
        machine(programs["automatic_unproved"])
        hashes = {name: digest(p) for name, p in programs.items()}
        print(json.dumps(hashes, sort_keys=True), flush=True)
        execute(work, programs)
        if bench:
            monitor = measure.monitor(work)
            time_case(work, programs, monitor, 256 << 10, 2048)
            time_case(work, programs, monitor, (16 << 20) + 9389, 32)
        if (stamp != tree_hash(root) or tree_hash(source.CASE) != before or release.inputs(report) != (label, control)
                or hashes != {name: digest(p) for name, p in programs.items()}):
            raise ValueError("Adler sources or programs changed")
    print("checked both Rust controls, strict kernel and automatic unproved translation")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path, help="release reach or standalone zlib-rs probe")
    parser.add_argument("--bench", action="store_true", help="measure one-core throughput and peak RSS")
    args = parser.parse_args()
    run(args.report.resolve(strict=True), args.bench)
