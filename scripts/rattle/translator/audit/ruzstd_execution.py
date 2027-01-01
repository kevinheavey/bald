"""Exercise the real Zstd sequence executor on preallocated ring buffers."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import shutil
import tempfile

import codec_verdict
import cpu
import dwarf_release
from measure import digest
from miniz_trace import observe
import ruzstd_frames as frames
from ruzstd_bits_frames import listing
import ruzstd_execution_cases as cases
import ruzstd_execution_source as source
import ruzstd_inputs
import ruzstd_strict as strict
from verified import WORKSPACE, package, tree_hash


EXECUTE = "ruzstd::decoding::sequence_execution::execute_sequences"
REPEAT = "ruzstd::decoding::decode_buffer::impl-DecodeBuffer::repeat"

MUTATIONS = [
    ("1..=3 => scratch[offset_value as usize - 1],", "1..=3 => scratch[0],", "goal returns,"),
    ("1..=2 => scratch[offset_value as usize],", "1..=2 => scratch[0],", "goal returns,"),
    ("3 => scratch[0] - 1,", "3 => scratch[0],", "goal returns,"),
    ("2 => {\n                scratch[2] = scratch[1];",
     "2 => {\n                scratch[2] = scratch[0];",
     "goal returns,"),
    ("if high > scratch.literals_buffer.len()",
     "if high >= scratch.literals_buffer.len()",
     "(grind (default_tactic)) (grind (default_tactic)) (grind (default_tactic)) (grind (default_tactic)) in"),
    ("wanted: high,", "wanted: seq.ll as usize,", "|     grind (default_tactic)\n"),
    ("scratch.literals_buffer[literals_copy_counter..high]",
     "scratch.literals_buffer[0..seq.ll as usize]",
     ("let copy : RunLiterals s.literals_buffer p q b mid = grind (default_tactic) in",) +
      ("(grind (default_tactic)) (grind (default_tactic)) (grind (default_tactic))",) * 2),
    ("ExecuteSequencesError::ZeroOffset",
     "ExecuteSequencesError::NotEnoughBytesForSequence { wanted: 0, have: 0 }",
     "(grind (default_tactic)) (grind (default_tactic)) (grind (default_tactic))"),
    (".repeat(actual_offset as usize, seq.ml as usize)?;",
     ".repeat(1, seq.ml as usize)?;",
     ("let repeat : RunMatch mid after (distance hs q.of q.ll) q.ml = grind (default_tactic) in",
      "(grind (default_tactic)) (grind (default_tactic)) (grind (default_tactic))")),
    ("seq_sum += seq.ml;", "seq_sum += seq.ll;", ("|     grind (default_tactic)\n",) * 2),
    ("scratch.literals_buffer[literals_copy_counter..];",
     "scratch.literals_buffer[0..];",
     "goal push-then-literals_copy_counter-len-ends,"),
    ("if literals_copy_counter < scratch.literals_buffer.len() {",
     "if literals_copy_counter > scratch.literals_buffer.len() {",
     "goal returns-clause-size,"),
]


def controls(work, roots, needed, library, code):
    folder = work / "controls"
    folder.mkdir()
    sources = [(name, root / "src", name == "rust_indexed") for name, root in roots.items()]
    return frames.compile_controls(folder, sources, library, needed, code)


def exercise(programs):
    request, expected, stats = cases.data(cases.samples())

    def check(actual):
        if actual != expected:
            i = next((i for i, (a, b) in enumerate(zip(actual, expected)) if a != b),
                     min(len(actual), len(expected)))
            raise ValueError(("sequence execution", i, expected[i:i + 80], actual[i:i + 80]))
        return stats

    codec_verdict.compare(programs, "sequence_execution", request, check, stats["sessions"])


def trace(work, app, gdb):
    # The optimized indexed client inlines execute_sequences. Track
    # its direct repeat call site separately from dictionary recursion.
    owner = "ruzstd::decoding::decode_buffer::run_sections"
    code = listing(app, owner)
    points = {"repeat": (REPEAT, []), "dict": (REPEAT + "_from_dict", []), "copy": (strict.COPY, [])}
    counts = {"repeat": 12, "dict": 6, "copy": 22}
    offsets = {}
    if f"<{EXECUTE}>" in code:
        points["block"] = EXECUTE, []
        counts["block"] = 12
        prefix = ["block", "repeat", "copy", "copy", "repeat"]
    else:
        base, = re.findall(rf"^([0-9a-f]+) <{re.escape(owner)}>:$", code, re.M)
        site, = re.findall(rf"^ +([0-9a-f]+):\s+call\s+[0-9a-f]+ <{re.escape(REPEAT)}>$", code, re.M)
        points["session"] = points["issue"] = owner, []
        offsets["issue"] = int(site, 16) - int(base, 16)
        counts.update(session=10, issue=10)
        prefix = ["session", "issue", "repeat", "copy", "copy", "issue"]
    request, expected, _ = cases.data(cases.probes())
    log, output = observe(work, app, gdb, request, points, offsets=offsets)
    if output != expected or Counter(log) != counts or log[:len(prefix)] != prefix:
        raise ValueError(("execution trace", log))
    print("observed execution and match calls", counts, flush=True)


def compare_observer(report, gdb, *, name, inputs, install, observe, exercise, trace, changes,
                     machine=strict.transfers):
    """Compare a private observer with both the original and the checked projection."""
    labels, needed = dwarf_release.select(report)
    original = ruzstd_inputs.checked()
    generated = package(labels["ruzstd"], "ruzstd")
    assets = [*inputs, source.history.CASE, original, generated, strict.CASE]
    before = [tree_hash(d) for d in assets]
    code = (inputs[0] / "client.rs").read_bytes()
    strict.raw_proof(labels)
    with (tempfile.TemporaryDirectory() as d,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix=f"{name}_") as a,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix=f"{name}_raw_") as b,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix=f"{name}_client_") as c):
        work, root, guest, client = map(Path, (d, a, b, c))
        strict.stage(root, labels, code)
        install(root / "ruzstd")
        observe(root / "ruzstd/src", indexed=True, verified=True)
        roots = source.controls(work, original, generated, observer=observe)
        shutil.copytree(roots["rust_staged"], guest / "ruzstd")
        programs = controls(work, roots, needed, root / "twox_hash", code)
        programs["raw_unproved"] = cpu.translated(client, f"//{guest.name}/ruzstd", code, False) / "queries"
        sources = [root, guest, client, *roots.values()]
        stamp = [tree_hash(d) for d in sources]
        app, harness = codec_verdict.verify_pair(root, "frames", "ruzstd", machine, changes)
        checked = codec_verdict.verdict(harness)
        programs["strict"] = app
        hashes = {name: digest(p) for name, p in programs.items()}
        print(json.dumps(hashes, sort_keys=True), flush=True)
        exercise(programs)
        if gdb:
            for build in ("raw_unproved", "strict"):
                trace(work, programs[build], gdb)
        if (stamp != [tree_hash(d) for d in sources] or before != [tree_hash(d) for d in assets]
                or hashes != {name: digest(p) for name, p in programs.items()}
                or codec_verdict.verdict(harness) != checked or codec_verdict.verdict(app) != hashes["strict"]
                or dwarf_release.select(report) != (labels, needed)):
            raise ValueError(f"{name} inputs changed during comparison")


def run(report, gdb):
    decoder = "ruzstd/src/decoding/sequence_execution.rt"
    compare_observer(report, gdb, name="execute", inputs=[source.CASE], install=source.install,
                     observe=source.observe, exercise=exercise, trace=trace,
                     changes=[(decoder, *item) for item in MUTATIONS])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("probe", type=Path, help="bald-validate-compression release probe")
    parser.add_argument("--gdb")
    args = parser.parse_args()
    run(args.probe.resolve(strict=True), args.gdb)
