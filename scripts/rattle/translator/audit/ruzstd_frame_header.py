"""Exercise the pinned ruzstd frame reader over byte slices and check all short reads."""
import argparse
from pathlib import Path
import subprocess

from codec_verdict import compare
from miniz_trace import observe
from ruzstd_execution import compare_observer
import ruzstd_frame_header_cases as cases
import ruzstd_frame_header_source as source
import ruzstd_strict as strict

READER = "ruzstd::decoding::frame::inspect_frame_header"
MUTATIONS = [
    ("self.0 >> 6", "self.0 >> 5", "goal returns,"),
    ("(self.0 >> 5) & 0x1", "(self.0 >> 4) & 0x1",
     "grind (bit_and-two-pow-sub-one 1 (k.args.self.now.field-0 / 32))"),
    ("(self.0 >> 2) & 0x1", "(self.0 >> 1) & 0x1",
     "grind (bit_and-two-pow-sub-one 1 (k.args.self.now.field-0 / 4))"),
    ("            3 => Ok(4),", "            3 => Ok(3),", "goal returns,"),
    ("            1 => Ok(2),", "            1 => Ok(1),", "goal returns,"),
    ("window_size < MAX_WINDOW_SIZE", "window_size <= MAX_WINDOW_SIZE",
     "grind (default_tactic, frame_span w grind, frame_bound (10 + w / 8) 41 omega,"),
    ("(window_base / 8) *", "(window_base / 16) *",
     "grind (default_tactic, frame_span w grind, frame_bound (10 + w / 8) 41 omega,"),
    ("Ok(self.frame_content_size())", "Ok(0)",
     "grind (default_tactic, frame_span w grind, frame_bound (10 + w / 8) 41 omega,"),
    ("0x184D2A50 <= magic_num", "0x184D2A50 < magic_num",
     "goal returns-then-magic_num-ne4247762216-clause-parsed,"),
    ("magic_num <= 0x184D2A5F", "magic_num < 0x184D2A5F",
     "goal returns-then-magic_num-ne4247762216-clause-parsed,"),
    ("return Err(err::MagicNumberReadError(e))", "return Err(err::FrameDescriptorReadError(e))",
     "goal returns-in-Err-clause-parsed,"),
    ("            return Err(err::FrameDescriptorReadError(e));",
     "            return Err(err::MagicNumberReadError(e));",
     "goal returns-in-Err-2-clause-parsed,"),
    ("    if let Err(e) = r.read_exact(&mut buf[0..1]) {\n        return Err(err::FrameDescriptorReadError(e));",
     "    if let Err(e) = r.read_exact(&mut buf[0..1]) {\n        return Err(err::WindowDescriptorReadError(e));",
     "goal returns-in-Err-3-clause-parsed,"),
    ("return Err(err::WindowDescriptorReadError(e))", "return Err(err::DictionaryIdReadError(e))",
     "goal returns-in-Err-4-clause-parsed,"),
    ("return Err(err::DictionaryIdReadError(e))", "return Err(err::FrameContentSizeReadError(e))",
     "goal returns-in-Err-5-clause-parsed,"),
    ("return Err(err::FrameContentSizeReadError(e))", "return Err(err::WindowDescriptorReadError(e))",
     "goal returns-in-Err-6-clause-parsed,"),
    ("if let Err(e) = r.read_exact(&mut buf) {\n        return Err(err::MagicNumberReadError(e));\n    }\n    let mut bytes_read = 4;",
     "if let Err(e) = r.read_exact(&mut buf) {\n        return Err(err::MagicNumberReadError(e));\n    }\n    let mut bytes_read = 5;",
     "goal returns-clause-parsed,"),
    ("r.read_exact(buf) {\n            return Err(err::DictionaryIdReadError(e));\n        }\n        bytes_read += dict_id_len;",
     "r.read_exact(buf) {\n            return Err(err::DictionaryIdReadError(e));\n        }\n        bytes_read += 1;",
     "goal returns-clause-parsed,"),
    ("r.read_exact(fcs_buf) {\n            return Err(err::FrameContentSizeReadError(e));\n        }\n        bytes_read += fcs_len;",
     "r.read_exact(fcs_buf) {\n            return Err(err::FrameContentSizeReadError(e));\n        }\n        bytes_read += 1;",
     "goal returns-clause-parsed,"),
]


def exercise(programs):
    samples = list(dict.fromkeys(cases.packets()))
    request, expected, coverage = cases.data(samples)

    def check(actual):
        if actual != expected:
            i = next((k for k, (a, b) in enumerate(zip(actual, expected)) if a != b),
                     min(len(actual), len(expected))) // cases.ROW.size
            offset = i * cases.ROW.size
            raise ValueError(("frame header", i, samples[i:i + 1],
                              expected[offset:offset + cases.ROW.size], actual[offset:offset + cases.ROW.size]))
        return coverage

    compare(programs, "frame_headers", request, check, len(samples))


def machine(app):
    asm = subprocess.check_output(["objdump", "-d", "--no-show-raw-insn", app], text=True)
    body = asm.partition(f"<{READER}>:")[2].split("\n\n", 1)[0]
    for fn in asm.split("\n\n"):
        name = fn.partition("<")[2].partition(">:")[0]
        if name.startswith("ruzstd::decoding::frame::read_") and f"<{name}>" in body:
            body += fn
    if "0xfd2fb528" not in body or "0x184d2a50" not in body:
        raise ValueError("review frame header dispatch")


def trace(work, app, gdb):
    samples = list(cases.examples())
    request, expected, _ = cases.data(samples)
    hits, answers = observe(work, app, gdb, request, {"header": (READER, [])})
    if answers != expected or hits != ["header"] * len(samples):
        raise ValueError(("frame header trace", hits))
    print("observed header calls", len(hits), flush=True)


def install(library):
    source.fse.reverse.install(library)
    source.install(library)


def run(report, gdb):
    path = "ruzstd/src/decoding/frame.rt"
    inputs = [source.CASE, strict.claims.CASE, source.fse.reverse.CASE]
    compare_observer(report, gdb, name="frame_header", inputs=inputs,
                     install=install, observe=source.observe, exercise=exercise, trace=trace,
                     changes=[(path, *item) for item in MUTATIONS], machine=machine)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("probe", type=Path, help="bald-validate-compression release probe")
    parser.add_argument("--gdb")
    args = parser.parse_args()
    run(args.probe.resolve(strict=True), args.gdb)
