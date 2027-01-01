"""Compare Bald's independent compressed-DWARF checker with a stock Rattle client."""
from collections import Counter
from hashlib import sha256
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

import dwarf_cases as cases
import dwarf_release as release
import dwarf_source as source
from measure import digest
from shard_cases import Frames
from verified import WORKSPACE, tree_hash


def validate(rows, reply):
    cursor = 0
    for case in rows:
        if cursor + 4 > len(reply):
            raise ValueError(("missing reply", case.name))
        length = int.from_bytes(reply[cursor:cursor+4], "little")
        cursor += 4
        if cursor + length > len(reply):
            raise ValueError(("truncated reply", case.name))
        case.validate(reply[cursor:cursor+length])
        cursor += length
    if cursor != len(reply):
        raise ValueError("unconsumed checker replies")


def compare(work, programs, samples, label):
    names = set()
    modes = Counter()
    totals = Counter()
    fingerprint = sha256()
    sizes = 0

    def batch():
        nonlocal sizes
        data = b"".join(case.request() for case in rows)
        original = None
        for name, program in programs.items():
            for _ in range(2):
                with tempfile.TemporaryDirectory(dir=work) as d:
                    path = Path(d)
                    (path / "requests.bin").write_bytes(data)
                    result = subprocess.run([program], cwd=d, capture_output=True, timeout=90)
                    if (result.returncode or result.stderr or result.stdout
                            or (path / "requests.bin").read_bytes() != data
                            or {p.name for p in path.iterdir()} != {"requests.bin", "answers.bin"}):
                        raise ValueError(("unexpected validator process", name, label, rows[0].name,
                                          result.returncode, result.stdout[:200], result.stderr[:500]))
                    out = (path / "answers.bin").read_bytes()
                    validate(rows, out)
                    if original is None:
                        original = out
                        sizes += len(out)
                        for part in (data, out):
                            fingerprint.update(len(part).to_bytes(8, "little"))
                            fingerprint.update(part)
                    elif out != original:
                        raise ValueError(("validator replies differ", label, rows[0].name, name))
        rows.clear()

    rows = []
    estimate = 0
    for case in samples:
        if not case.name or case.name in names:
            raise ValueError(("duplicate request", case.name))
        names.add(case.name)
        rows.append(case)
        estimate += len(case.args) + len(case.expected) + case.remainder
        modes[case.op] += 1
        # Successful/failed decodes and shrink decisions have Boolean
        # replies. Expansion and prepare give counts or typed diagnostics.
        if case.op in (1, 3):
            totals["true" if case.expected[1] else "false"] += 1
        else:
            totals[("ok", "malformed", "unsupported")[case.expected[0]]] += 1
        if estimate >= 8 << 20:
            batch()
            estimate = 0
    if rows:
        batch()
    if not names:
        raise ValueError("empty DWARF comparison")
    print(json.dumps(dict(group=label, cases=len(names), modes=modes, results=totals, bytes=sizes,
                          sha256=fingerprint.hexdigest()), sort_keys=True), flush=True)


def run(report, linker=None):
    before = tree_hash(source.CASE)
    labels, needed = release.select(report)
    original, focused = source.build()
    print("validator release", len(needed), "target libraries", labels, flush=True)
    with (tempfile.TemporaryDirectory() as a,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="dwarf_") as b):
        work, root = Path(a), Path(b)
        programs = release.controls(work, needed, original, focused)
        programs["rattle_unproved"] = release.client(root, labels, focused)
        hashes = {name: digest(path) for name, path in programs.items()}
        print("validator binaries", json.dumps(hashes, sort_keys=True), flush=True)
        stamp = tree_hash(root)
        frames = Frames()
        compare(work, programs, cases.streams(frames), "streams")
        compare(work, programs, cases.upstream_cases(frames), "corpus")
        compare(work, programs, cases.expand_cases(), "expansion")
        compare(work, programs, cases.shrink_cases(), "compression")
        compare(work, programs, cases.prepare_cases(), "prepare")
        if linker:
            encoder, decoders, check = linker
            pairs = cases.paired(encoder, work, frames)
            inputs, outputs = zip(*pairs, strict=True)
            check(work, decoders, inputs, "paired-inputs")
            compare(work, programs, outputs, "paired-validation")
        if (hashes != {name: digest(path) for name, path in programs.items()} or tree_hash(root) != stamp
                or before != tree_hash(source.CASE) or source.build() != (original, focused)
                or release.select(report) != (labels, needed)):
            raise ValueError("validator inputs changed")
    print("matched original Rust, focused Rust and unproved Rattle twice", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("probe", type=Path, help="bald-validate-compression release probe directory")
    run(parser.parse_args().probe.resolve(strict=True))
