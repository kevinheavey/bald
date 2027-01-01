"""Prove history, checksums and resumed match output. Test raw, zlib and gzip window operations."""
import argparse
import json
from pathlib import Path
import tempfile

import adler_assembly
import adler_combine
import adler_vector_source as vector
import codec_check
import cpu
import inflate_check
import inflate_match
import inflate_match_source as match
import inflate_resume_cases
import inflate_window_cases as cases
import inflate_window_source as source
import inflate_writer
import inflate_writer_source as writer
from measure import digest
from verified import WORKSPACE, package, tree_hash
import zlib_release as release
import zlib_stream

WINDOW = [
    ("dst[..src.len()].copy_from_slice(src);", "dst[..src.len()].fill(0);", "returns-clause-bytes"),
    ("adler32(start_checksum, src)", "adler32(1, src)", "returns-clause-sum"),
    ("*checksum = adler32(*checksum, non_window_slice);", "*checksum = adler32(*checksum, window_slice);",
     "take-append-drop pos xs, joined"),
    ("usize::min(wsize - self.next, slice.len())", "usize::min(wsize, slice.len())",
     "checked_subslice-dst-allowed"),
    ("self.next = start_part.len();", "self.next = 0;", "returns-clause-state"),
    ("self.have += dist;", "self.have = dist;", "returns-clause-state"),
    ("if self.next == self.size() {", "if self.next > self.size() {", "returns-clause-state"),
    ("[self.next..][..end_part.len()].copy_from_slice(end_part);", "[..end_part.len()].copy_from_slice(end_part);",
     "λ added. grind (lengths, elements)"),
    ("adler32_fold_copy(*checksum, dst, start_part);", "adler32_fold_copy(1, dst, start_part);",
     "take-append-drop pos xs, joined"),
    ("adler32(checksum, tail)", "adler32(1, tail)", "returns-clause-empty"),
]
RESUME = [
    ("window.extend(b.filled(), true, &mut check);", "window.extend(b.filled(), false, &mut check);",
     "complete-value.ensures.checked"),
    ("window.extend(b.filled(), true, &mut check);", "window.extend(&[], true, &mut check);", "returns-clause-status"),
    ("window.next, window.have, distance as usize, left);", "0, window.have, distance as usize, left);",
     "slow-last-requires"),
    ("window.next, window.have, distance as usize, left);",
     "window.next, window.have, distance as usize, len as usize);", "returns-clause-status"),
    ("inflate_window::complete(check, c.filled())", "inflate_window::complete(check, b.filled())",
     "interrupted-returns-clause-bytes k fits"),
    ("let mut check = seed;", "let mut check = 1;", "complete-value.ensures.checked"),
]


def run(report):
    label, control = release.inputs(report)
    generated = package(label, "zlib_rs") / "src"
    assets = (source.CASE, writer.CASE, match.CASE, adler_assembly.CASE, vector.CASE, vector.scalar.ROOT / "adler")
    before = [tree_hash(p) for p in assets]
    flags, original = adler_combine.source()
    code = (match.CASE / "stream.rs").read_bytes()
    with (tempfile.TemporaryDirectory() as d,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="history_proof_") as a,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="history_raw_") as b,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="history_client_") as c,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="history_wire_") as e):
        work, root, raw, app, wire = map(Path, (d, a, b, c, e))
        source.checksum(root, control, label)
        window = inflate_check.stage(root, control, source, check="windowcheck", libraries=("adler",))
        resume = source.restart(root, control)

        # Preserve every byte of the original methods in the three raw clients.
        # The public streams use the uninstrumented release units.
        inflate_check.instrument(raw / "zlib_rs", generated, source, guest=True)
        clients = inflate_check.controls(work, original, control, flags, source)
        streams = {p.name: p for p in zlib_stream.programs(work, code, control)}
        (wire / "source.rs").write_bytes(code)
        stamp = [tree_hash(p) for p in (work, root, raw)]
        streams["translated"] = release.runtime(wire, "resume", code, [label], [label])
        clients["raw_unproved"] = cpu.translated(app, f"//{raw.name}/zlib_rs", inflate_check.driver(source), False) / "queries"
        strict = codec_check.verify(root, window, "windowcheck", "inflate_window", WINDOW)
        streams["strict"] = codec_check.verify(root, resume, "check", "inflate_match", RESUME)
        for p in (strict, streams["strict"]):
            adler_assembly.machine(p)
        inflate_writer.machine(streams["strict"])
        binaries = dict(clients, **streams, windowcheck=strict)
        hashes = {name: digest(p) for name, p in binaries.items()}
        print(json.dumps(hashes, sort_keys=True), flush=True)
        inflate_check.exercise(dict(clients, strict=strict), cases)
        inflate_check.exercise(clients, cases, gzip=True)
        inflate_match.compare(streams, inflate_resume_cases)
        if (stamp != [tree_hash(p) for p in (work, root, raw)] or before != [tree_hash(p) for p in assets]
                or release.inputs(report) != (label, control) or adler_combine.source() != (flags, original)
                or hashes != {name: digest(p) for name, p in binaries.items()}):
            raise ValueError("window sources or binaries changed")
    print("verified indexed zlib history and resumption, compared raw window, gzip CRC and public streams")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path, help="selected zlib-rs 0.6.9 Bald reach or release probe")
    run(parser.parse_args().report.resolve(strict=True))
