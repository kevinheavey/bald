"""Bounded verification of the real disjoint write kernels.

Kani receives excerpts of the original methods and functions in a
disposable Rust crate. Model completion orders of entire disjoint jobs.
Scheduler behavior, instruction interleavings and the Rust memory model
are outside this check. The append fixture checks the parallel branch
below its real threshold, specializing on each possible filtered length.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import tempfile
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from kani_coverage import INCOMPLETE, check_report

from prefetch import SOURCE

ASSETS = Path(__file__).resolve().parent / "write_proofs"
APPEND_COUNTS = range(4)
HARNESS = {
    "disjoint_ranges": 2,
    "spare_to_live": 2,
    "split_and_move": 3,
    "append_pieces": 1,  # one witness per filtered length
    "mark_and_scatter": 3,
}
FAULTS = {
    "disjoint_ranges": ("self.ptr.add(range.start)", "self.ptr.add(0)", "range and guard bytes"),
    "spare_to_live": ("slots.truncate(len);", "slots.truncate(capacity);", "spare is not exposed"),
    "split_and_move": ("slots.push(head);", "slots.insert(0, head);", "matching"),
    "append_pieces": ("out.set_len(start + total)", "out.set_len(total)", "published length"),
    "mark_and_scatter": ("if count != items {", "if count > items {", "duplicate and padding rejection"),
}


def fragment(source, first, end):
    start = source.index(first)
    return source[start:source.index(end, start)]


def proof_input(jobs=APPEND_COUNTS[-1]):
    if jobs not in APPEND_COUNTS:
        raise ValueError("invalid append job count")
    original = SOURCE.read_text()
    if sha256(original.encode()).hexdigest() != "26e6fe7eae04a9adf7496a74f5b197774ad232c3117e81efe2e2e84514321d7c":
        raise ValueError("review the source excerpts against the new worker")
    text = [
        "#![allow(dead_code)]",
        fragment(original, "use std::marker::PhantomData;", "union SeededOnceSlot"),
        fragment(original, "pub struct SharedMut", "    /// Prefault in"),
        fragment(original, "    /// Convert the allocation", "/// Fault in the pages"),
        fragment(original, "pub struct SharedInit", "/// Expose an initialized prefix"),
        fragment(original, "fn split_parts<", "#[cfg(kani)]"),
        fragment(original, "fn mark_ordinals<", "/// Merge per-shard"),
    ]
    append = original[original.index("pub fn append_runs<"):]
    # A symbolic pieces allocation makes CBMC run out of memory. Run a
    # separate proof for each possible filtered length. The guard makes
    # the allocation request identical and the harness checks the guard
    # against an independent count, including on the early return.
    partition = fragment(append, "    let start = out.len();", "    let write =")
    capacity = "Vec::with_capacity(runs.len())"
    if partition.count(capacity) != 1:
        raise ValueError("changed pieces allocation")
    text += [
        f"const APPEND_JOBS: usize = {jobs};",
        "fn append_branch<'r>(out: &mut Vec<u8>, runs: impl Iterator<Item=&'r [u8]>) -> bool {",
        fragment(append, "    let runs: Vec", "    if total < PARALLEL_APPEND").replace("Vec<&[T]>", "Vec<&[u8]>"),
        "    if runs.len() != APPEND_JOBS { return false; }",
        partition.replace(capacity, "Vec::with_capacity(APPEND_JOBS)"),
        # swap_remove gives each possible next job one choice. Each is
        # taken only once, as required of the actual Rayon iterator.
        """    while !pieces.is_empty() {
            let pick = kani::any::<u8>() as usize % pieces.len();
            let (piece,run) = pieces.swap_remove(pick);""",
        fragment(append, "            for (slot, &value)", "        });"),
        "    }",
        fragment(append, "    // SAFETY: the pieces partition", "\n}"),
        "    true\n}",
    ]
    for file in ("storage.rs", "moves.rs", "ranks.rs"):
        text.append((ASSETS / file).read_text())
    merged = "\n".join(text)
    if re.findall(r"#\[kani::proof\]\s*#\[kani::unwind\(\d+\)\]\s*fn (\w+)", merged) != list(HARNESS):
        raise ValueError("changed harness set")
    return merged


def test_source(name, negative, jobs=APPEND_COUNTS[-1]):
    text = proof_input(jobs)
    if negative:
        old, new, _ = FAULTS[name]
        if text.count(old) != 1:
            raise ValueError(f"changed control site for {name}")
        text = text.replace(old, new)
    return text


def verify_case(name, negative, jobs):
    with tempfile.TemporaryDirectory() as tmp:
        source = test_source(name, negative, jobs)
        if name == "append_pieces":
            print(f"Checking append with {jobs} nonempty runs", flush=True)
        file = Path(tmp) / "write.rs"
        file.write_text(source)
        cmd = ["kani", str(file), "--harness", name, "--exact", "--output-format", "terse"]
        run = subprocess.run(cmd, cwd=tmp, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        log = run.stdout
        print(log, flush=True)
        if file.read_text() != source or test_source(name, negative, jobs) != source:
            raise ValueError("proof changed")
        if negative:
            if (not run.returncode or INCOMPLETE.search(log) or "VERIFICATION:- FAILED" not in log
                    or f"Verification failed for - {name}" not in log or FAULTS[name][2] not in log
                    or "unwinding assertion loop" in log):
                raise ValueError("wrong failure for " + name)
        else:
            run.check_returncode()
            check_report(log.splitlines(), {name: HARNESS[name]}, exact=True)
        print(name, "detected fault" if negative else "verified", sha256(source.encode()).hexdigest(), flush=True)


def verify(name, faults):
    counts = APPEND_COUNTS if name == "append_pieces" else (APPEND_COUNTS[-1],)
    for jobs in counts:
        verify_case(name, False, jobs)
        if faults:
            verify_case(name, True, jobs)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--faults", action="store_true")
    parser.add_argument("--harness", action="append", choices=HARNESS)
    options = parser.parse_args()
    if "0.68.0" not in subprocess.check_output(["kani", "--version"], text=True):
        raise ValueError("use the repository's Kani 0.68.0")
    for current in options.harness or HARNESS:
        verify(current, options.faults)
