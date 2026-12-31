"""Time the release graph, a source-rewrite control, and the Rattle binary."""
import json
from pathlib import Path
import sys
import tempfile

import cpu
import simd_controls
from measure import measure
from memchr_release import DIR, execute, inputs, proof, rust
from verified import WORKSPACE, single_release

# Fresh process per sample. Use enough calls to amortize process startup.
CASES = [
    ("coff", 0, 27, 3_000_000),
    ("one", 1, 15, 5_000_000),
    ("one", 1, 4096, 400_000),
    ("three", 2, 127, 3_000_000),
    ("three", 2, 4096, 300_000),
    ("prepared-8", 3, 64, 3_000_000),
    ("setup-8", 4, 64, 1_000_000),
    ("prepared-8", 3, 4096, 200_000),
    ("prepared-40", 5, 4096, 200_000),
    ("setup-40", 6, 4096, 150_000),
]


def controls(tmp, run, tests, bench, layouts=None):
    entry, original, selected, _ = single_release(run, cpu.REQUEST, "memchr", ["alloc", "default", "std"])
    variants = simd_controls.sources(tmp, "memchr", entry, original)
    return simd_controls.controls(tmp, "memchr", variants, selected, tests, bench, execute, layouts)


def main(run):
    label, detector, selected, parser, info = inputs(run)
    status = proof(label, detector)
    print(json.dumps({"library": label, "proof": status, "timed_rattle_verdict": False}), flush=True)
    tests = (DIR / "memchr_client.rs").read_bytes() + b"\n" + parser
    bench = (DIR / "memchr_bench.rs").read_bytes() + b"\n" + parser
    with (tempfile.TemporaryDirectory() as folder,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="timed_finder_") as tmp):
        work = Path(folder)
        programs = {"cargo": rust(work, bench, selected)}
        programs.update(controls(work, run, tests, bench))
        programs["rattle"] = cpu.translated(Path(tmp), label, bench, False) / "queries"
        for name, case, size, count in CASES:
            if case == 0:
                value = len(b"target_name")
            elif case <= 2:
                value = size - 1
            else:
                value = size - (8 if case <= 4 else 40)
            print(json.dumps({"operation": name, "bytes": size, "rounds": count}), flush=True)
            measure(programs, f"{count * value}\n".encode(), args=list(map(str, [case, size, count])), repeats=16)
    if inputs(run) != (label, detector, selected, parser, info):
        raise RuntimeError("changed search inputs")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
