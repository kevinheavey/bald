"""Compare the unchanged cache consumer and its translated hash dependency."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import cpu
from native_release import compiler
from twox_release import DIR, consumer, execute, strict
from verified import ROOT, WORKSPACE, tree_hash

REQUEST = "bald-input-cache-check"
CRATE = REQUEST.replace("-", "_")
INPUT = ROOT.parents[2] / "crates" / REQUEST
FLAGS = ["twox-hash/std", "twox-hash/xxhash3_64", "twox-hash/xxhash64"]
LENGTHS = [0, 1, 4, 16, 17, 64, 128, 239, 240, 241, 255, 256, 257, 511, 1024, 1025, 4096, 65536]


def inputs(run):
    flags = ["--features=" + ",".join(FLAGS)]
    entry, source, dep, expected, detector, simd = consumer(run, REQUEST, REQUEST, INPUT, flags=flags)
    if entry["features"] or entry["transformations"] or entry["classification"] != "identity":
        raise ValueError("changed cache consumer")
    if tree_hash(source / "src") != expected[CRATE]["original_sha256"]:
        raise ValueError("cache sources differ from Cargo")
    return entry["label"], dep, expected, detector, simd, client(INPUT / "tests")


def client(tests):
    """Keep the release integration test bodies, replacing the Rust test runner."""
    src = (DIR / "cache_client.rs").read_bytes()
    for name, expected in [("table_checks", 1), ("rewritten_checks", 3)]:
        body = (tests / f"{name}.rs").read_bytes()
        pattern = rb"(?m)^#\[test\]\nfn ([a-z_]+)\(\) \{"
        functions = re.findall(pattern, body)
        if body.count(b"#[test]") != expected or len(functions) != expected:
            raise ValueError(f"review integration harness for {name}")
        src += f"\nmod {name} {{\n".encode() + body.replace(b"#[test]\n", b"")
        src += b"\npub fn run() {\n" + b"".join(f + b"();\n" for f in functions) + b"}\n}\n"
    return src + b"\nfn run_integration_tests() { table_checks::run(); rewritten_checks::run(); }\n"


def rows(output):
    expected = [("revision", v) for v in [0, 1, 1 << 64, (1 << 127) + 7, (1 << 128) - 1]]
    expected.extend(("keys", size) for size in [0, 2, 1026])
    for size in LENGTHS:
        expected.append(("identity", size))
        expected.extend(("file", size, n, i) for n in [0, size // 2, size, size + 1, size + 4096, size + 8255]
                        for i in range(7))
    counts = {"revision": 2, "keys": 5, "identity": 4, "file": 7}
    for line, prefix in zip(output.decode("ascii").splitlines(), expected, strict=True):
        words = line.split()
        if (len(words) != counts[prefix[0]] or words[:len(prefix)] != list(map(str, prefix))
                or not all((word in ("true", "false") if i == 5 else word.isdecimal())
                           for i, word in enumerate(words[1:], 1))):
            raise ValueError(f"unexpected cache observation {line[:80]}")
    return len(expected)


def main(run):
    checked = inputs(run)
    label, dependency, expected, detector, simd, source = checked
    evidence = strict(dependency, detector, simd, consumer=label)
    with (tempfile.TemporaryDirectory() as folder,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="cache_check_") as work):
        stage = Path(work)
        reference = Path(folder) / "control"
        flags = compiler([REQUEST], [CRATE], expected=expected, features=FLAGS)
        subprocess.run([*flags, "-", "-o", reference], input=source, check=True)
        output = execute([reference])
        cases = rows(output)
        out = cpu.translated(stage, label, source, True)
        programs = [(reference, None), (out / "queries", None), (out / "logged", 0), (out / "logged", 1)]
        for _ in range(2):
            for program, flag in programs:
                if execute([program], flag) != output:
                    raise ValueError(f"cache comparison failed {program}, detector {flag}")
        stamp = tree_hash(stage)
    if inputs(run) != checked:
        raise ValueError("changed cache inputs")
    print(json.dumps(dict(**evidence, label=label, hash_library=dependency, rows=cases, repetitions=2,
                          integration_tests=4, file_rewrites=len(LENGTHS) * 6 * 7, corrupt_revisions=5 * 32 * 255,
                          runtime_build=stamp, execution="UNPROVED", source=sha256(source).hexdigest(),
                          output=sha256(output).hexdigest())))


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
