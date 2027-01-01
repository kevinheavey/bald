"""Check the paired DEFLATE match proof and exercise the same matches through Inflate."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
from random import Random
import subprocess
import tempfile

import codec_check
import inflate_match_cases as cases
import inflate_match_source as source
import inflate_writer
from measure import digest
from ruzstd_release import execute
from verified import WORKSPACE, tree_hash
import zlib_release as release
import zlib_stream

MUTATIONS = [
    ("if (dist as usize - written) > have", "if (dist as usize - written) >= have",
     "returns-then-sub-have-clause-status"),
    ("from = window_next - op;", "from = 0;", "part grind grind grind grind grind grind grind in"),
    ("op = window_next;", "op = len as usize;", "extend_from_window_help-then-truncating_cast-written-requires"),
    ("len as usize - op,", "len as usize,", "copy_match_help-requires"),
    ("copy = usize::min(copy, left);", "copy = usize::min(remaining, left);", "extend_from_window_help-requires"),
    ("return Exit::Short(remaining);", "return Exit::Short(0);", "returns-then-is_full-clause-status"),
    ("remaining -= copy;", "remaining -= 1;", "found no proof"),
    ("(quick, limited)", "(limited, quick)", "returns-clause-status"),
]


def trace(gdb, work, programs):
    rng = Random(1)
    samples = [cases.Case(9, rng.randbytes(n), rng.randbytes(k), d, 258, 257)
               for n, k, d in ((0, 31, 1), (512, 3, 4), (519, 13, 31), (23, 0, 24), (327, 0, 327), (1022, 0, 512))]
    commands = """set breakpoint pending off
break 'zlib_rs::inflate::inflate_fast_help_avx2'
commands
silent
printf "HIT\\n"
continue
end
run
"""
    for room, hits in ((260, len(samples)), (257, 0)):
        request = b"".join(c.stream(room, c.wire()) for c in samples)
        expected = execute(programs["cargo"], request)
        for name in ("cargo", "translated"):
            with tempfile.TemporaryDirectory(dir=work) as d:
                root = Path(d)
                (root / "commands").write_text(commands)
                (root / "requests.bin").write_bytes(request)
                run = subprocess.run([gdb, "-nx", "-q", "-batch", "-iex", "set auto-load off",
                                      "-ex", "set disable-randomization off", "-x", "commands", programs[name]],
                                     cwd=root, capture_output=True, timeout=90, text=True,
                                     env=dict(os.environ, DEBUGINFOD_URLS=""))
                if (run.returncode or "exited normally" not in run.stdout or "not defined" in run.stderr
                        or run.stdout.splitlines().count("HIT") != hits or "Breakpoint 1 at" not in run.stdout
                        or (root / "requests.bin").read_bytes() != request or (root / "answers.bin").read_bytes() != expected):
                    raise ValueError(("unexpected AVX2 hits", name, room, run.stdout[-400:], run.stderr[:400]))
            print(name, "room", room, "AVX2 entries", hits, flush=True)


def compare(programs, fixtures=cases):
    samples = list(fixtures.samples())
    indexed, expected, streams, stats = fixtures.data(samples)
    print(json.dumps(stats, sort_keys=True), flush=True)
    reference = None
    for name, program in programs.items():
        request = indexed if name == "strict" else streams
        for _ in range(2):
            reply = execute(program, request)
            if name == "strict":
                wanted = expected
            else:
                if reference is None:
                    counts = cases.validate(samples, reply)
                    print(json.dumps(counts, sort_keys=True), flush=True)
                    reference = reply
                wanted = reference
            if reply != wanted:
                pos = next((i for i, p in enumerate(zip(reply, wanted)) if p[0] != p[1]), min(len(reply), len(wanted)))
                raise ValueError((name, "reply byte", pos, reply[pos:pos+20], wanted[pos:pos+20]))
        print(name, "matched twice", len(reply), sha256(reply).hexdigest(), flush=True)


def run(report, gdb=None):
    label, control = release.inputs(report)
    before = tree_hash(source.CASE)
    code = (source.CASE / "stream.rs").read_bytes()
    with (tempfile.TemporaryDirectory() as tmp,
          tempfile.TemporaryDirectory(prefix="match_raw_", dir=WORKSPACE) as raw,
          tempfile.TemporaryDirectory(prefix="match_", dir=WORKSPACE) as proof):
        work, guest, root = map(Path, (tmp, raw, proof))
        programs = {p.name: p for p in zlib_stream.programs(work, code, control)}
        (guest / "source.rs").write_bytes(code)
        programs["translated"] = release.runtime(guest, "matches", code, [label], [label])
        target = source.stage(root, control)
        stamp = tree_hash(root)
        programs["strict"] = codec_check.verify(root, target, "check", source.CASE.name, MUTATIONS)
        inflate_writer.machine(programs["strict"])
        hashes = {name: digest(p) for name, p in programs.items()}
        print(json.dumps(hashes, sort_keys=True), flush=True)
        compare(programs)
        if gdb:
            trace(gdb, work, programs)
        if (tree_hash(root) != stamp or tree_hash(source.CASE) != before or release.inputs(report) != (label, control)
                or hashes != {name: digest(p) for name, p in programs.items()}):
            raise ValueError("match client inputs or binaries changed")
    print("checked strict match expansion and unproved Inflate stream behavior")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path, help="selected zlib-rs 0.6.9 Bald reach or release probe")
    parser.add_argument("--gdb", help="check optimized path selection in Cargo and translated code")
    args = parser.parse_args()
    run(args.report.resolve(strict=True), args.gdb)
