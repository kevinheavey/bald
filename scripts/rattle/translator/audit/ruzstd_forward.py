"""Check the forward FSE bit reader including error variants, exact positions, rewinds and panics."""
import argparse
from pathlib import Path
import signal
import subprocess
import tempfile

import codec_verdict
from measure import digest
from miniz_trace import observe
import ruzstd_forward_cases as cases
from ruzstd_forward_mutations import MUTATIONS
import ruzstd_forward_source as source
from ruzstd_inputs import checked
from ruzstd_release import execute, inputs, FEATURES
from section_source import checked as check_source
from verified import WORKSPACE, tree_hash

READ = "forward::input::impl-BitReader-s::get_bits"


def rust(work):
    flags = ["rustc", "-O", "-Cpanic=abort", "-Ctarget-cpu=x86-64-v3"]
    cfg = [option for name in FEATURES for option in ("--cfg", f'feature="{name}"')]
    library = work / "libforward.rlib"
    app = work / "control"
    subprocess.run([*flags, "--edition=2018", "--crate-type=rlib", "--crate-name=forward", *cfg,
                    checked() / source.FILE, "-o", library], check=True)
    subprocess.run([*flags, "--edition=2024", "--extern", f"forward={library}", source.CASE / "client.rs",
                    "-o", app], check=True)
    return app


def machine(app):
    listing = subprocess.check_output(["objdump", "-d", "--no-show-raw-insn",
                                       "--disassemble=" + READ, app], text=True)
    if not all(op in listing for op in ("shrx ", "shlx ", "$0x40,")):
        raise ValueError("review optimized field extraction")


def trace(work, program, gdb):
    ops = [(0, 4), (0, 7), (1, 1), (0, 2), (0, 65), (0, 64), (0, 21), (1, 10), (0, 20)]
    request, expected, _ = cases.data([(bytes(range(12)), ops)])
    targets = {"read": (READ, ["$rsi", "*(unsigned long*)$rdi"])}
    hits, response = observe(work, program, gdb, request, targets)
    # The one-bit return after a 7-bit field mirrors the FSE code. Both
    # errors must leave the cursor in place before the subsequent read.
    if (response != expected or hits != ["read 4 0", "read 7 4", "read 2 10", "read 65 12",
                                        "read 64 12", "read 21 76", "read 20 66"]):
        raise ValueError(("wrong read positions", hits))
    print("observed forward reads", hits, flush=True)


def aborts(program, sig):
    # Run each expected abort in a separate process. Rust's bounds
    # diagnostic adds the index and length to Rattle's shorter message.
    checked_cases = 0
    for source_bytes, ops, message in cases.panics():
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            request = cases.request(source_bytes, ops)
            (root / "requests.bin").write_bytes(request)
            run = subprocess.run([program], cwd=root, capture_output=True, timeout=30)
            if sig == signal.SIGABRT and message == "index out of bounds":
                size = len(source_bytes)
                message += f": the len is {size} but the index is {size}"
            if (run.returncode != -sig or b"panicked at " not in run.stderr or run.stdout
                    or b"\n" + message.encode() + b"\n" not in run.stderr
                    or (root / "answers.bin").exists() or (root / "requests.bin").read_bytes() != request):
                raise ValueError(("wrong panic", ops, run.returncode, run.stderr[:400]))
            checked_cases += 1
    print("observed panics", checked_cases, sig.name, flush=True)


def run(report, gdb):
    initial = inputs(report)
    selected = initial[1]
    if check_source(selected / source.FILE, source.DIGEST) != check_source(checked() / source.FILE, source.DIGEST):
        raise ValueError("staged reader changed")
    assets = [source.CASE, source.REVERSE]
    before = [tree_hash(p) for p in assets]
    with (tempfile.TemporaryDirectory() as name,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="forward_bits_") as stage):
        work, root = Path(name), Path(stage)
        oracle = rust(work)
        source.stage(root, selected)
        stamp = tree_hash(root)
        changes = [("forward/src/input.rt", *item) for item in MUTATIONS]
        app, _ = codec_verdict.verify(root, "check", machine, changes)
        hashes = digest(oracle), codec_verdict.verdict(app)
        request, expected, stats = cases.data(cases.cases())
        print("forward reader", stats, "binaries", hashes, flush=True)
        for program, sig in ((oracle, signal.SIGABRT), (app, signal.SIGILL)):
            for _ in range(2):
                actual = execute(program, request)
                if actual != expected:
                    first = next((i for i, (x, y) in enumerate(zip(actual, expected)) if x != y),
                                 min(len(actual), len(expected)))
                    raise ValueError((program, first, expected[first:first + 32], actual[first:first + 32]))
            aborts(program, sig)
        if gdb:
            trace(work, app, gdb)
        if (initial != inputs(report) or stamp != tree_hash(root) or before != [tree_hash(p) for p in assets]
                or hashes != (digest(oracle), codec_verdict.verdict(app))):
            raise ValueError("changed forward inputs")
    print("original Rust and strict Rattle matched both times", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("probe", type=Path, help="ruzstd@0.8.3 release probe")
    parser.add_argument("--gdb", help="trace individual bit positions")
    args = parser.parse_args()
    run(args.probe.resolve(strict=True), args.gdb)
