"""Check the debug compressor's cached input references without a storage service."""
import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
import subprocess
import tempfile

import bald_codec_source
import codec_cache_cases as cases
import codec_verdict
import inflate_check
from miniz_trace import observe
from section_source import once
from shard_release import section
from verified import WORKSPACE, tree_hash
from zlib_split import compare


CASE = Path(__file__).with_suffix("")
LIB = CASE / "records"
FILE = "records/src/lib.rt"
WORD = "part-returns-then-word-len-clause-policy k = grind"
TAG = "part-returns-then-tag-eq0-clause-policy k = grind"
OFFSET = "part-returns-then-word-input-clause-policy k = grind"
SIZE = "part-returns-then-count-input-clause-policy k = grind"
REFERENCE = "part-returns-clause-policy k = grind"
STEP = "grind (proceed)"
MUTATIONS = [
    (FILE, "header[offset + 2]", "header[offset + 1]", "grind (get_elem?-eq-get_or a 0 {n = i},"),
    (FILE, "bytes[0] != 1", "bytes[0] == 1", "goal returns-then-bytes-eq1-clause-policy,"),
    (FILE, "bytes.len() - 1 > limit", "bytes.len() - 1 >= limit", "goal returns-then-len-limit-clause-policy,"),
    (FILE, "field(bytes, 1)", "field(bytes, 0)", "goal returns-clause-policy,"),
    (FILE, "len < minimum", "len <= minimum", "goal returns-clause-policy,"),
    (FILE, "len > limit", "len >= limit", "goal returns-clause-policy,"),
    (FILE, "input * 2 + 4096;", "input * 2 + 4095;", "goal returns-then-len-limit-clause-policy,"),
    (FILE, "let tag = bytes[at];", "let tag = bytes[at + 1];", (WORD, TAG, OFFSET, SIZE, REFERENCE)),
    (FILE, "word > room", "word >= room", WORD),
    (FILE, "start + word, start", "start + word - 1, start", (TAG, "goal returns-then-tag-eq0-clause-valid,")),
    (FILE, "tag != 1", "tag != 2", (OFFSET, REFERENCE)),
    (FILE, "at < 9", "at <= 9", OFFSET),
    (FILE, "word > input", "word >= input", OFFSET),
    (FILE, "count > input - word", "count >= input - word", SIZE),
    (FILE, "count > room", "count >= room", SIZE),
    (FILE, "at + 9, word, count", "at + 8, word, count", (REFERENCE, "goal returns-clause-source,")),
    (FILE, "out[at..at + n].copy_from_slice(&data[start..start + n]);", "out[at..at + n].fill(0);",
     "grind (default_tactic, lengths, elements)"),
    (FILE, "used == out.len()", "used <= out.len()",
     (STEP, "grind (proceed, take_of_length-le", "goal returns-then-pos-len-clause-accepted,")),
    (FILE, "return (2, pos, used, i)", "return (0, pos, used, i)", (STEP, "goal returns-then-step-eq2-clause-accepted,")),
    (FILE, "if step.0 == 0", "if step.0 == 1", (STEP, "goal write-requires,")),
    (FILE, "out, used, source, step.2", "out, used, source, 0", STEP),
    (FILE, "used += step.3", "used = step.3", STEP),
    (FILE, "pos = step.1;", "pos = step.2;", (STEP, "goal loop-pos-smaller,")),
    (FILE, "i += 1;", "i += 0;", STEP),
]


def client(checked):
    unpack = section(bald_codec_source.store(), "fn word(", "#[cfg(test)]")
    code = once((CASE / "client.rs").read_text(), "@UNPACK@", unpack.rstrip())
    code = once(code, "@CHECK@", (CASE / "check.rs").read_text().rstrip() if checked else "")
    code = once(code, "@INSPECT@", (CASE / "inspect.rs").read_text().rstrip() if checked else "        assert_eq!(mode, 0);")
    return once(code, "@COMPARE@", "        compare(&mut out, mode, minimum, record, source, actual);" if checked else "")


def stage(work, root):
    rust = work / "original.rs"
    rust.write_text(client(False))
    subprocess.run(["rustc", "--edition=2024", "-Copt-level=3", "-Cdebug-assertions=no", "-Cpanic=abort",
                    "-Dwarnings", rust, "-o", work / "original"], check=True)
    checked = work / "checked.rs"
    checked.write_text(client(True))
    inflate_check.library(root, LIB, (LIB / "lib.rt").read_text(), edition=2024)
    inflate_check.client(root, "check", checked, ["records"], driver=CASE / "proofs")


def machine(app):
    names = subprocess.check_output(["nm", app], text=True)
    for target in ("check::original", "records::reconstruct"):
        if f" T {target}\n" not in names:
            raise ValueError(("missing original or checked record decoder", target))


def batch(items, details):
    data = bytearray()
    expected = bytearray()
    counts = Counter()
    for source, record, minimum in items:
        query, reply = cases.sample(source, record, minimum, details=details)
        data.extend(query)
        expected.extend(reply.response(details))
        counts[("ok", "short", "malformed", "header")[reply.code]] += 1
        counts["literals"] += reply.tags.count(0)
        counts["references"] += reply.tags.count(1)
        counts["prefix_errors"] += int(reply.code != cases.OK and bool(reply.made))
        counts["output"] += len(reply.made)
    return data, expected, counts


def exercise(work, app, gdb):
    for details in (False, True):
        data, expected, counts = batch(cases.samples(), details)
        if not details:
            compare(work / "original", data, expected, "Rust unpack")
        compare(app, data, expected, "record prefix" if details else "strict unpack")
        print("records", details, dict(counts), sha256(expected).hexdigest(), "twice", flush=True)
    if not all(counts[k] for k in ("ok", "short", "malformed", "header", "literals", "references", "prefix_errors")):
        raise ValueError("missing cache record coverage")
    questions, answers = zip(*cases.probes())
    compare(app, b"".join(questions), b"".join(answers), "word bounds")
    print("record proposals", len(questions), sha256(b"".join(answers)).hexdigest(), "twice", flush=True)
    if gdb:
        data, expected, counts = batch(cases.traced(), True)
        hits, answer = observe(work, app, gdb, data, {
            "original": ("check::original", []), "checked": ("records::reconstruct", []),
        })
        order = []
        for args in cases.traced():
            order.append("original")
            if cases.decode(*args).code != cases.HEADER:
                order.append("checked")
        if answer != expected or order != hits:
            raise ValueError(("wrong cache reconstruction trace", order, hits))
        print("cache traces", dict(Counter(hits)), flush=True)


def run(gdb):
    stamp = tree_hash(CASE)
    with tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="codec_cache_") as tmp, tempfile.TemporaryDirectory() as work:
        root = Path(tmp)
        stage(Path(work), root)
        app, _ = codec_verdict.verify(root, "check", machine, MUTATIONS)
        exercise(Path(work), app, gdb)
        if stamp != tree_hash(CASE):
            raise ValueError("changed reconstruction inputs")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gdb", type=Path)
    run(parser.parse_args().gdb)
