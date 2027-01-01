"""Check Zstd FSE entries, bit counts and error paths against Rust and an independent model."""
import argparse
from collections import Counter
from itertools import chain
from pathlib import Path
import re
import subprocess
import tempfile

import codec_verdict
from measure import digest
from miniz_trace import observe
from ruzstd_bits_frames import FORWARD, REFILL, listing
import ruzstd_fse_cases as cases
import ruzstd_fse_frames as frames
from ruzstd_fse_mutations import MUTATIONS
import ruzstd_fse_source as source
from ruzstd_inputs import checked
from ruzstd_release import FEATURES, execute, inputs
from verified import WORKSPACE, tree_hash

TABLE = "ruzstd::fse::fse_decoder::impl-FSETable::"


def control(work, original, *, main=None, client=None):
    private = work / "src"
    for path, code in original.items():
        dest = work / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text(code)
    (private / "lib.rs").write_text(main if main is not None else (source.CASE / "lib.rs").read_text())
    if client is None:
        client = source.CASE / "client.rs"
    flags = ["rustc", "-O", "-Cpanic=abort", "-Ctarget-cpu=x86-64-v3"]
    cfg = [option for name in FEATURES for option in ("--cfg", f'feature="{name}"')]
    lib, app = work / "libruzstd.rlib", work / "control"
    subprocess.run([*flags, "--edition=2018", "--crate-type=rlib", "--crate-name=ruzstd", *cfg,
                    private / "lib.rs", "-o", lib], check=True)
    subprocess.run([*flags, "--edition=2024", "--extern", f"ruzstd={lib}", client,
                    "-o", app], check=True)
    tests = work / "tests"
    subprocess.run(["rustc", "-O", "-Ctarget-cpu=x86-64-v3", "--edition=2018", "--crate-name=ruzstd",
                    "--test", *cfg, private / "lib.rs", "-o", tests], check=True)
    return app, tests


def upstream(tests, harness):
    name = "bit_io::bit_reader_reverse::test::it_works"
    names = harness.with_name("ruzstd.tests.test-list").read_text().splitlines()
    match = re.fullmatch(r"([0-9a-f]{1,16}) ruzstd::" + re.escape(name), names[0])
    if len(names) != 1 or not match:
        raise ValueError(("different reader tests", names))
    for _ in range(2):
        control = subprocess.run([tests, "--test-threads=1"], text=True, capture_output=True, check=True, timeout=30)
        result = subprocess.run([harness, match[1]], capture_output=True, timeout=30)
        if (f"test {name} ... ok" not in control.stdout or "1 passed; 0 failed" not in control.stdout
                or control.stderr or result.returncode != 50 or result.stderr or result.stdout):
            raise ValueError(("reader test failed", control, result))
    print("checked original upstream reader test", name, flush=True)


def machine(app):
    for name in ("read_probabilities", "build_decoding_table"):
        asm = listing(app, TABLE + name)
        if not all(op in asm for op in ("lzcnt ", "shlx ")):
            raise ValueError(("review FSE optimized table arithmetic", name))


def trace(work, app, gdb):
    request, expected, _ = cases.data(cases.small())
    points = {"read": (FORWARD, ["$rsi", "*(unsigned long*)$rdi"]),
              "refill": (REFILL, []), "decode": ("check::decode", [])}
    for name in ("build_decoding_table", "read_probabilities", "reinit_from"):
        points[name] = (TABLE + name, [])
    hits, response = observe(work, app, gdb, request, points)
    count = Counter(hit.split()[0] for hit in hits)
    reads = [hit for hit in hits if hit.startswith("read ")]
    # 4 header bits, a zero probability, one returned bit, a two-bit
    # zero run and the five remaining probabilities, including -1.
    full = ["read 4 0", "read 7 4", "read 2 10", "read 7 12", "read 7 18", "read 6 24", "read 6 30", "read 6 35"]
    if (response != expected or reads != full + full[:4] + [full[0]] * 2 + full
            or count != {"read": 22, "build_decoding_table": 18, "decode": 7, "read_probabilities": 5,
                         "reinit_from": 5, "refill": 2}):
        raise ValueError(("review table reads", hits))
    print("observed FSE paths", dict(count), "first table", full, flush=True)


def run(report, gdb):
    selected = inputs(report)
    original = source.plain(checked())
    if original != source.plain(selected[1]):
        raise ValueError("FSE source differs")
    assets = [source.CASE, source.reverse.CASE, source.forward.CASE]
    before = [tree_hash(p) for p in assets]
    with (tempfile.TemporaryDirectory() as name,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="fse_bits_") as stage):
        work, root = Path(name), Path(stage)
        rust, tests = control(work, original)
        source.stage(root, selected[1])
        stamp = tree_hash(root)
        changes = [("ruzstd/src/fse/fse_decoder.rt", *item) for item in MUTATIONS]
        app, harness = codec_verdict.verify_pair(root, "check", "ruzstd", machine, changes)
        upstream(tests, harness)
        hashes = digest(rust), digest(tests), codec_verdict.verdict(app), codec_verdict.verdict(harness)
        request, expected, stats = cases.data(chain(cases.cases(), frames.prefixes()))
        print("FSE corpus", stats, "binaries", hashes, flush=True)
        for program in (rust, app):
            for _ in range(2):
                actual = execute(program, request)
                if actual != expected:
                    i = next((i for i, (a, b) in enumerate(zip(actual, expected)) if a != b),
                             min(len(actual), len(expected)))
                    raise ValueError((program, i, expected[i:i + 48], actual[i:i + 48]))
        if gdb:
            trace(work, app, gdb)
        if (selected != inputs(report) or stamp != tree_hash(root) or before != [tree_hash(p) for p in assets]
                or hashes != (digest(rust), digest(tests), codec_verdict.verdict(app), codec_verdict.verdict(harness))):
            raise ValueError("changed FSE inputs")
    print("original Rust and strict Rattle matched twice", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("probe", type=Path, help="ruzstd@0.8.3 release probe")
    parser.add_argument("--gdb", help="trace real FSE table and reader calls")
    args = parser.parse_args()
    run(args.probe.resolve(strict=True), args.gdb)
