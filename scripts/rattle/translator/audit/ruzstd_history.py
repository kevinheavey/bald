"""Verify preallocated ruzstd matches and compare with the actual decoder's raw buffers."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

import codec_check
import cpu
from measure import digest
from native_release import artifacts
import ruzstd_history_cases as cases
import ruzstd_history_source as source
import ruzstd_inputs
import ruzstd_release as release
from section_source import once
from verified import WORKSPACE, tree_hash


MUTATIONS = [
    ("&& copy_at_least <=", "&& copy_at_least != 0 && copy_at_least <=", "returns-clause-wrote k = grind"),
    ("src_ptr += COPY_AT_ONCE_SIZE;", "src_ptr += 8;", "loop-src_ptr-preserved k = grind"),
    ("usize::min(len, self.cap - self.tail);", "usize::min(len, self.cap - self.tail - 1);",
     "grind (first.1 i, second.1 j)"),
    ("start_idx += chunksize;", "start_idx += 1;", "k.ranges-returned-self-buffer"),
    ("self.total_output_counter <= self.window_size", "self.total_output_counter < self.window_size",
     "goal returns-clause-status"),
    ("got: self.dict_content.len(),", "got: bytes_from_dict,", "goal returns-then-bytes_from_dict-len-clause-short"),
    ("self.buffer.extend(dict_slice);\n            }",
     "self.buffer.extend(dict_slice);\n                self.total_output_counter += match_length as u64;\n            }",
     "goal returns-clause-count"),
    ("buf_len: self.buffer.len(),", "buf_len: offset,", "goal returns-clause-distant"),
    ("let high = low + match_length;", "let high = self.dict_content.len();",
     "goal extend-else-bytes_from_dict-match_length-requires"),
]


def driver():
    return once((source.CASE / "client.rs").read_text(), "history::", "ruzstd::").encode()


def controls(work, original, generated, expected):
    flags, _ = artifacts([release.REQUEST], ["ruzstd", "twox_hash"], expected=expected)
    n = flags.index("--extern")
    ext, base, another, dep = flags[n:]
    if (flags[1] != "--edition=2024" or ext != "--extern" or ext != another
            or not base.startswith("ruzstd=") or not dep.startswith("twox_hash=")):
        raise ValueError("unexpected release graph")
    cfg = [arg for feature in release.FEATURES for arg in ("--cfg", f'feature="{feature}"')]
    programs = {}
    for name, root in [("rust_original", original), ("rust_staged", generated)]:
        directory = work / name
        directory.mkdir()
        target = directory / "libruzstd.rlib"
        subprocess.run([flags[0], "--edition=2018", *flags[2:n], "--crate-name", "ruzstd",
                        "--crate-type", "rlib", "-Cembed-bitcode=yes", *cfg,
                        "--extern", dep, root / "src/lib.rs", "-o", target], check=True)
        path = directory / "run"
        subprocess.run([*flags[:n], "--extern", f"ruzstd={target}", "-", "-o", path],
                       input=driver(), check=True)
        programs[name] = path
    return programs


def exercise(programs):
    records, expected, info = cases.data(cases.samples())
    print(json.dumps(info, sort_keys=True), flush=True)
    for name, path in programs.items():
        for _ in range(2):
            actual = release.execute(path, records)
            if actual != expected:
                i = next((i for i, pair in enumerate(zip(actual, expected)) if pair[0] != pair[1]),
                         min(len(actual), len(expected)))
                raise ValueError((name, "history byte", i, actual[i:i+24], expected[i:i+24]))
        print(name, "matched twice", flush=True)


def run(report):
    inputs = release.inputs(report)
    label, generated, dep, expected, detector, simd, _ = inputs
    upstream = ruzstd_inputs.checked()
    before = tree_hash(source.CASE)
    proof = release.proof(label, dep, detector, simd)
    print(json.dumps(dict(raw_dependency=proof), sort_keys=True), flush=True)
    with (tempfile.TemporaryDirectory() as d,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="history_") as a,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="ring_raw_") as b,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="ring_client_") as c):
        work, root, guest, client = map(Path, (d, a, b, c))
        original, staged = work / "ruzstd", guest / "ruzstd"
        source.instrument(original, upstream, True)
        source.instrument(staged, generated, False)
        target = source.stage(root, generated)
        stamp = [tree_hash(p) for p in (original, staged, root)]
        programs = controls(work, original, staged, expected)
        programs["strict_history"] = codec_check.verify(root, target, "check", "history", MUTATIONS)
        raw = cpu.translated(client, f"//{guest.name}/ruzstd", driver(), False)
        programs["raw_unproved"] = raw / "queries"
        hashes = {name: digest(p) for name, p in programs.items()}
        print(json.dumps(hashes, sort_keys=True), flush=True)
        exercise(programs)
        if (stamp != [tree_hash(p) for p in (original, staged, root)] or tree_hash(source.CASE) != before
                or release.inputs(report) != inputs or ruzstd_inputs.checked() != upstream
                or hashes != {name: digest(p) for name, p in programs.items()}):
            raise ValueError("history sources or executables changed")
    print("checked two Rust controls, the unproved raw translation and the strict preallocated history client")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path, help="release ruzstd 0.8.3 probe")
    run(parser.parse_args().report.resolve(strict=True))
