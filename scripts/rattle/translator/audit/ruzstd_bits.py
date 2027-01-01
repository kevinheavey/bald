"""Prove and exercise the selected ruzstd reverse reader and successive three-field operations."""
import argparse
from collections import Counter
import json
from pathlib import Path
import struct
import subprocess
import tempfile

import codec_verdict
from measure import digest
from miniz_trace import observe
import ruzstd_bits_cases as cases
from ruzstd_bits_mutations import MUTATIONS
import ruzstd_bits_source as source
from ruzstd_inputs import checked
from ruzstd_release import execute, inputs
from verified import WORKSPACE, tree_hash

REFILL = "reverse::impl-BitReaderReversed-s::refill"


def machine(app):
    body = subprocess.check_output(["objdump", "-d", "--no-show-raw-insn",
                                    "--disassemble=reverse::exercise", app], text=True)
    calls, shifts = body.count("<" + REFILL + ">"), body.count("shrx ")
    if calls < 4 or shifts < 6 or "$0x38," not in body:
        raise ValueError(("review the three-field fast path", calls, shifts))
    print("refill sites and BMI2 shifts", calls, shifts, flush=True)


def control(work):
    # The bit_io module has no dependencies. Compile its identical Rust
    # statements and the private test access with the release target.
    flags = ["rustc", "-O", "-Ctarget-cpu=x86-64-v3"]
    lib = work / "libreverse.rlib"
    app = work / "check"
    subprocess.run([*flags, "--edition=2018", "--crate-type=rlib", "--crate-name=reverse", "-", "-o", lib],
                   input=source.code(checked(), rust=True).encode(), check=True)
    subprocess.run([*flags, "--edition=2024", "--extern", f"reverse={lib}", source.CASE / "client.rs",
                    "-o", app], check=True)
    return app


def trace(work, app, debugger):
    request, expected, counts = cases.data(cases.small())
    sweep = Counter()
    for data, widths, _ in cases.small():
        state = cases.Window(data, sweep)
        for row in struct.iter_unpack("<BBB", widths):
            state.operation(2, *row)
    hits, actual = observe(work, app, debugger, request, {"refill": (REFILL, [])})
    if actual != expected or hits != ["refill"] * (counts["refill"] + sweep["refill"]):
        raise ValueError(("wrong windows in reverse reader", len(hits)))
    print("observed refills", len(hits), "including grouped reads", sweep["refill"], flush=True)


def run(report, gdb):
    selected = inputs(report)
    folder = selected[1]
    if source.plain(folder) != source.plain(checked()):
        raise ValueError("staged reverse reader changed")
    assets = tree_hash(source.CASE)
    with (tempfile.TemporaryDirectory() as name,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="reverse_bits_") as stage):
        work, root = Path(name), Path(stage)
        rust = control(work)
        source.stage(root, folder)
        stamp = tree_hash(root)
        changes = [("reverse/src/lib.rt", *item) for item in MUTATIONS]
        app, _ = codec_verdict.verify(root, "check", machine, changes)
        request, expected, info = cases.data(cases.cases())
        hashes = digest(rust), codec_verdict.verdict(app)
        print(json.dumps(dict(info, binaries=hashes, repetitions=2), sort_keys=True), flush=True)
        for program in (rust, app):
            for _ in range(2):
                result = execute(program, request)
                if result != expected:
                    pos = next((i for i, (x, y) in enumerate(zip(result, expected)) if x != y),
                               min(len(result), len(expected)))
                    raise ValueError((program, pos, result[pos:pos + 32], expected[pos:pos + 32]))
        if gdb:
            trace(work, app, gdb)
        if (stamp != tree_hash(root) or selected != inputs(report) or assets != tree_hash(source.CASE)
                or hashes != (digest(rust), codec_verdict.verdict(app))):
            raise ValueError("changed reader inputs")
    print("original Rust and strict Rattle matched the whole-stream model twice", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("probe", type=Path, help="ruzstd@0.8.3 release probe")
    parser.add_argument("--gdb", help="trace refill calls")
    args = parser.parse_args()
    run(args.probe.resolve(strict=True), args.gdb)
