"""Compare snapshot decoding at every width in the checked application."""
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import application
import cpu
from native_release import compiler
from twox_release import checked_unit, execute
from verified import ROOT, WORKSPACE, package, tree_hash

SOURCE = ROOT.parents[2] / "crates/bald-cache-codec/src"
REQUEST = "bald-cache-codec"
READER = "bald-binary-read"
GRAPH = {REQUEST: [READER, "bald-binary-write", "twox_hash"],
         READER: ["bytemuck"], "bald-binary-write": [], "bytemuck": [], "twox_hash": []}
FEATURES = ["bytemuck/avx512_simd", "bytemuck/derive", "bytemuck/extern_crate_alloc",
            "twox-hash/std", "twox-hash/xxhash64"]
LENGTHS = [0, 1, 2, 3, 8, 15, 16, 17, 31, 32, 63, 64, 127, 128, 239, 240, 241, 255, 256, 512,
           1023, 1024, 1025, 4097, 65536]


def tests():
    """Call all upstream unit test bodies with the same public library items."""
    prefix = b"extern crate alloc;\nuse bald_binary_read::endian::{ByteOrder,Le};\nuse bald_cache_codec::*;\n"
    main = (SOURCE / "lib.rs").read_bytes()
    _, body = main.split(b"#[cfg(test)]\nmod tests {\n")
    if not body.endswith(b"}\n"):
        raise ValueError("review the codec test module boundary")
    extra = (SOURCE / "indices/tests.rs").read_bytes()
    prefix += b"mod tuple_tests { use bald_cache_codec::indices::{encode, decode};\n"
    if not extra.startswith(b"use super::{decode, encode};\n"):
        raise ValueError("review the indices test imports")
    extra = extra.removeprefix(b"use super::{decode, encode};\n")
    chunks = []
    for item, count in [(extra, 3), (body[:-2], 7)]:
        symbols = re.findall(rb"(?m)^ *#\[test\]\n *fn ([a-z0-9_]+)\(\) \{", item)
        if len(set(symbols)) != count or item.count(b"#[test]") != count:
            raise ValueError("review changed test inventory")
        chunks.append(item.replace(b"#[test]\n", b"\n") + b"\npub fn run() {\n" +
                      b"".join(b"    " + name + b"();\n" for name in symbols) + b"}\n}\n")
    return prefix + chunks[0] + b"mod wire_tests {\n" + chunks[1]


def client(widths):
    if (not widths or widths != sorted(set(widths))
            or any(type(n) is not int or not 1 <= n <= 4096 for n in widths)):
        raise ValueError("review width inventory")
    data = Path(__file__).with_suffix(".rs.in").read_bytes()
    for key, values in [(b"WIDTHS", widths), (b"LENGTHS", LENGTHS)]:
        marker = b"/*" + key + b"*/"
        if data.count(marker) != 1:
            raise ValueError("changed codec client template")
        data = data.replace(marker, b",".join(str(v).encode() for v in values))
    return tests() + data


def inventory(note, data):
    marker = note["marker"]
    bounds = note["bounds"]
    active, tests_only = note["selected_widths"], note["additional_test_widths"]
    if any(type(n) is not int or not 1 <= n <= 4096 for n in active + tests_only):
        raise ValueError("invalid record width")
    widths = sorted(active + tests_only)
    source = (SOURCE / "lib.rs").read_bytes()
    expected = []
    for name in ("count", "list"):
        at = source.index(f"pub fn {name}<const MIN_RECORD_LEN:".encode()) + len("pub fn ")
        expected.append(dict(function="bald_cache_codec::{impl#1}::" + name + "@1",
                             parameter="MIN_RECORD_LEN", byte=at))
    if (note["validated"] is not True or note["rule"] != "positive const parameter"
            or note["provider"] != "bald_cache_codec" or note["source"] != "lib.rs"
            or note["checked"] != ["library", "test"] or note["classification"] != "application subset"
            or not active or active != sorted(active) or tests_only != sorted(tests_only)
            or len(widths) != len(set(widths)) or not {8, 12, 13} <= set(widths)
            or bounds != expected
            or marker != "__Width" + sha256(expected[0]["function"].encode()).hexdigest()[:10]):
        raise ValueError("review changed positive width evidence")
    # Remove the two recorded bounds, the associated value and the witness
    # declarations. The rest must be the original source byte for byte.
    prefix = f"\n#[doc(hidden)] pub struct {marker}<const N: usize>;\n"
    prefix += f"#[doc(hidden)] pub trait {marker}Bound {{ const VALUE: ::core::num::NonZeroUsize; }}\n"
    body, separator, witnesses = data.partition(prefix)
    names = rf"impl {marker}Bound for {marker}<([0-9]+)> \{{ const VALUE: ::core::num::NonZeroUsize = "
    names += r"match ::core::num::NonZeroUsize::new\(([0-9]+)\)"
    tail = (' { ::core::option::Option::Some(value) => value, '
            '::core::option::Option::None => ::core::panic!("{}", "records require at least one byte"), }; }\n')
    actual = re.findall(names + re.escape(tail), witnesses)
    if (not separator or actual != [(str(n), str(n)) for n in widths]
            or re.sub(names + re.escape(tail), "", witnesses)):
        raise ValueError("width implementations differ from the recorded values")
    bound = f" where crate::{marker}<MIN_RECORD_LEN>: crate::{marker}Bound "
    value = f"<crate::{marker}<MIN_RECORD_LEN> as crate::{marker}Bound>::VALUE"
    constant = 'const { NonZeroUsize::new(MIN_RECORD_LEN).expect("records require at least one byte") }'
    if body.count(bound) != 2 or body.count(value) != 1:
        raise ValueError("unexpected record width use")
    restored = body.replace(bound, "").replace(value, constant).encode()
    if restored != source:
        raise ValueError("changed record codec outside the width projection")
    return widths


def projection(source, staged, change):
    """Undo just the subsequent slice layout edit to check the intermediate hashes."""
    code = (staged / "lib.rs").read_bytes()
    site, = change["sites"]
    short = b"crate::__sz"
    marker = b"\n#[inline(always)] const fn __sz"
    head, separator, tail = code.rpartition(marker)
    at = site["byte"]
    if (not separator or sha256(separator + tail).hexdigest() != change["helper_sha256"]
            or change["fixed_width"] is not True or site["operation"] != "bytes" or site["file"] != "lib.rs"
            or head[at:at + len(short)] != short):
        raise ValueError("unexpected final layout helper")
    reduced = head[:at] + b"size_of_val" + head[at + len(short):]
    with tempfile.TemporaryDirectory() as folder:
        copy = Path(folder) / "src"
        shutil.copytree(source, copy)
        (copy / "lib.rs").write_bytes(code)
        if tree_hash(copy) != tree_hash(staged):
            raise ValueError("unexpected changes outside the codec root")
        (copy / "lib.rs").write_bytes(reduced)
        return reduced, tree_hash(copy)


def inputs(run):
    manifest, read, entries, expected = application.survey(run, GRAPH)
    report = read("report.json")
    detector, simd = checked_unit(manifest, read, entries["twox_hash"])
    entry = entries[REQUEST]
    staged = package(entry["label"], "bald_cache_codec") / "src"
    note = report["widths"][REQUEST]
    changed = entry["transformations"]
    reduced, reduced_hash = projection(SOURCE, staged, changed[-1])
    if (report["libraries"]["bytemuck"]["decision"] != "application subset"
            or Path(expected["bald_cache_codec"]["source"]) != SOURCE / "lib.rs"
            or note["input_sha256"] != sha256((SOURCE / "lib.rs").read_bytes()).hexdigest()
            or note["output_sha256"] != sha256(reduced).hexdigest()
            or [r["rule"] for r in changed] != ["positive const parameter", "slice layout"]
            or changed[0] != dict(note, classification="experimental", application="bald",
                                  reduced_sha256=reduced_hash, source_sha256=tree_hash(SOURCE))):
        raise ValueError("different codec capture")
    widths = inventory(note, reduced.decode())
    return (manifest["id"], manifest["status"], {k: e["label"] for k, e in entries.items()}, expected,
            detector["label"], simd, note, widths, client(widths))


def rows(output, widths):
    lines = output.decode("ascii").splitlines()
    if not lines or lines[0] != "tests 7 3":
        raise ValueError("upstream tests did not finish")
    total = accepted = 0
    for line, width in zip(lines[1:len(widths) + 1], widths, strict=True):
        # All prefixes up through nine full records plus a trailing byte.
        cases = 7 * (10 + 9 * width)
        valid = sum((9 - n) * width + 2 for n in (0, 1, 2, 7, 8, 9))
        if line != f"width {width} {cases} {valid}":
            raise ValueError(f"unexpected width result {line}")
        total += cases
        accepted += valid
    for line, length in zip(lines[1 + len(widths):], LENGTHS, strict=True):
        tag, size, value = line.split(" ")
        if (tag != "checksum" or size != str(length) or value != str(int(value))
                or not 0 <= int(value) < 1 << 64):
            raise ValueError(f"unexpected checksum result {line}")
    return dict(count_and_list=total, accepted=accepted, rejected=total - accepted,
                checksums=len(LENGTHS), upstream_tests=10)


def main(run):
    checked = inputs(run)
    capture, status, labels, expected, detector, simd, note, widths, data = checked
    verdict = dict(cpu.detector_proof(detector), codec_verdict_attempted=False)
    with (tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="codec_") as folder,
          tempfile.TemporaryDirectory() as tmp):
        stage = Path(folder)
        reference = Path(tmp) / "control"
        flags = compiler([REQUEST, READER], ["bald_cache_codec", "bald_binary_read"],
                         expected=expected, features=FEATURES)
        subprocess.run([*flags, "-", "-o", reference], input=data, check=True)
        output = execute([reference])
        cases = rows(output, widths)
        out = cpu.translated(stage, labels[REQUEST], data, True, dependencies=[labels[READER]])
        for _ in range(2):
            for program, flag in [(reference, None), (out / "queries", None), (out / "logged", 0), (out / "logged", 1)]:
                if execute([program], flag) != output:
                    raise ValueError(f"codec comparison failed {program}, detector {flag}")
        stamp = tree_hash(stage)
    if inputs(run) != checked:
        raise ValueError("changed application inputs")
    print(json.dumps(dict(**cases, capture=capture, linker_status=status, proof=verdict, simd=simd,
                          labels=labels, repetitions=2, application_widths=note["selected_widths"],
                          test_widths=note["additional_test_widths"], execution="UNPROVED", runtime_build=stamp,
                          source=sha256(data).hexdigest(), output=sha256(output).hexdigest())))


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve(strict=True))
