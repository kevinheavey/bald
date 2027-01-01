"""Compare the raw zlib-rs reader with a strict indexed reader and a mathematical stream."""
import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import adler_combine
import codec_check
import cpu
import inflate_bits_cases as cases
import inflate_bits_source as source
from measure import digest
from research import bazel
from ruzstd_release import execute
from section_source import once
from verified import WORKSPACE, package, tree_hash
import zlib_release as release


MUTATIONS = [
    ("(self.bits_used as usize) < n", "(self.bits_used as usize) <= n", "grind (more r.bytes.now r.ptr"),
    ("Err(ReturnCode::Ok);", "Err(ReturnCode::BufError);", "goal returns-then-ptr-end-clause-empty"),
    ("(63 ^ self.bits_used)", "(55 ^ self.bits_used)", "grind (advance b grind, count b grind)"),
    ("self.bit_buffer |= read", "self.bit_buffer ^= read", "impl-BitReader-a-refill-returns-clause-word k = grind"),
    ("self.bit_buffer >>= n;", "self.bit_buffer >>= 1;", "`impl-BitReader-a-drop_bits` has goals"),
    ("self.ptr - len as usize", "self.ptr", "goal returns-clause-cursor"),
    ("let value = value & ((1 << bits) - 1);", "let value = value & ((1 << bits) - 2);",
     "impl-BitReader-a-prime-sub-allowed k h = grind"),
    ("buf[len] = self.bit_buffer as u8;", "buf[len] = 0;", "grind (div-div-eq-div-mul h (2 ^ m) 256"),
    ("usize::min(buf.len(), self.bytes_remaining())", "usize::min(buf.len(), 0)",
     "k.min-number_of_bytes.result) r.bytes.now"),
    ("bytes_remaining_including_buffer() < 15", "bytes_remaining_including_buffer() <= 15",
     "goal returns-clause-cursor"),
    ("hold & ((1u64 << n) - 1)", "hold & ((1u64 << n) - 1) & 255", "grind (bit_and-two-pow-sub-one n s.bit_buffer"),
]


def driver():
    return once((source.CASE / "client.rs").read_text(), "inflate_bits::", "zlib_rs::").encode()


def controls(work, original, control, flags):
    programs = {}
    shutil.copyfile(original.parent / "README.md", work / "README.md")
    for name, src in [("rust_original", original), ("rust_staged", control)]:
        root = work / name
        source.instrument(root, src)
        extra = release.control_args(flags[0], root, root)
        path = root / "check"
        subprocess.run([*flags[:flags.index("-L")], *extra, "-", "-o", path], input=driver(), check=True)
        programs[name] = path
    return programs


def machine(path):
    # Check the fully inlined strict client, which has no Rust CPU helper.
    asm = subprocess.check_output(["objdump", "-d", "--disassemble=inflate_bits::exercise", path], text=True)
    for op in (r"shlx\s+%r\w+,\(%r\w+,%r\w+,1\),%r\w+", r"shrx\s", r"xor\s+\$0x3f,", r"or\s+\$0x38,"):
        if not re.search(r"\b" + op, asm):
            raise ValueError(("review the inlined x86-64-v3 refill", op))
    print("inlined full-word load with BMI2 shift and cursor update", flush=True)


def exercise(programs):
    records, expected, stats = cases.data(cases.samples())
    print(json.dumps(stats, sort_keys=True), flush=True)
    for name, path in programs.items():
        for _ in range(2):
            actual = execute(path, records)
            if actual != expected:
                i = next((i for i, pair in enumerate(zip(actual, expected)) if pair[0] != pair[1]),
                         min(len(actual), len(expected)))
                raise ValueError((name, "reader byte", i, actual[i:i+32], expected[i:i+32]))
        print(name, "matched twice", flush=True)


def run(path):
    label, control = release.inputs(path)
    generated = package(label, "zlib_rs") / "src"
    before = tree_hash(source.CASE)
    flags, original = adler_combine.source()
    # Keep the remaining full-library proof gap separate from the indexed proof.
    check = bazel(label, check=False)
    if check.returncode == 0:
        raise ValueError("review newly available release proof")
    print(json.dumps(release.check_diagnostics(label, check.stderr), sort_keys=True), flush=True)
    with (tempfile.TemporaryDirectory() as d,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="bits_") as a,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="raw_bits_") as b,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="bits_client_") as c):
        work, root, guest, app = map(Path, (d, a, b, c))
        target = source.stage(root, generated)
        source.instrument(guest / "zlib_rs", generated, True)
        programs = controls(work, original, control, flags)
        stamp = [tree_hash(p) for p in (work, guest, root)]
        raw = cpu.translated(app, f"//{guest.name}/zlib_rs", driver(), False)
        programs["raw_unproved"] = raw / "queries"
        programs["strict_reader"] = codec_check.verify(root, target, "check", "inflate_bits", MUTATIONS)
        machine(programs["strict_reader"])
        hashes = {name: digest(p) for name, p in programs.items()}
        print(json.dumps(hashes, sort_keys=True), flush=True)
        exercise(programs)
        if (stamp != [tree_hash(p) for p in (work, guest, root)] or tree_hash(source.CASE) != before
                or release.inputs(path) != (label, control) or adler_combine.source() != (flags, original)
                or hashes != {name: digest(p) for name, p in programs.items()}):
            raise ValueError("bit reader inputs or executables changed")
    print("checked both Rust readers, the raw translation and the strict indexed reader")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path, help="selected zlib-rs 0.6.9 Bald reach or release probe")
    run(parser.parse_args().report.resolve(strict=True))
