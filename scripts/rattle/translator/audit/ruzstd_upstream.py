"""Compare the actual upstream tests and every Rust zstd interoperability call."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import signal
import socket
from struct import unpack_from
import subprocess

import ruzstd_cargo as cargo
from measure import digest
from verified import TARGET

CASE = Path(__file__).with_name("ruzstd_frames")
TESTS = {
    "encoding::frame_compressor::tests::very_simple_compress": "D",
    "encoding::frame_compressor::tests::aaa_compress": "D",
    "encoding::frame_compressor::tests::fuzz_targets": "EDDEDD",
    "tests::encode_corpus::test_encode_corpus_files_uncompressed_original_decompressor": "D" * 101,
    "tests::encode_corpus::test_encode_corpus_files_compressed_original_decompressor": "D" * 101,
}


def records(raw, expected):
    pos = 0
    for op in expected:
        if raw[pos:pos + 1] != op.encode():
            raise ValueError(("unexpected interoperability operation", op, pos))
        pos += 1
        for _ in range(2):
            if pos + 8 > len(raw):
                raise ValueError("missing interoperability call length")
            n, = unpack_from("<Q", raw, pos)
            pos += 8 + n
            if pos > len(raw):
                raise ValueError("truncated interoperability call")
    if pos != len(raw):
        raise ValueError("unexpected extra zstd call")
    return sha256(raw).hexdigest()


def interact(peer, cwd, args, ops):
    # Neither executable starts another process. The host wires up
    # stdin/stderr for just this test using an ordinary socket pair.
    parent, child = socket.socketpair()
    with parent, child, subprocess.Popen([peer], cwd=cwd, stdin=parent, stdout=parent,
                                         stderr=subprocess.PIPE) as process:
        parent.close()
        try:
            result = subprocess.run(args, cwd=cwd, stdin=child, stderr=child, stdout=subprocess.PIPE,
                                    timeout=120)
            child.close()
            _, error = process.communicate(timeout=30)
        finally:
            if process.poll() is None:
                process.kill()
        if process.returncode or error:
            raise ValueError(("Rust zstd peer failed", process.returncode, error[:1200]))
    path = cwd / "interop.bin"
    record = records(path.read_bytes(), ops)
    path.unlink()
    return result, record


def methods(text):
    result = {}
    for row in text.splitlines():
        m = re.fullmatch(r"([a-f0-9]{1,16}) ruzstd::([\w:]+)( panics )?", row)
        if not m or m[2] in result:
            raise ValueError(("unexpected ruzstd test", row))
        result[m[2]] = (m[1], m[3] is not None)
    if len(result) != 62 or len({i for i, _ in result.values()}) != 62 or sum(p for _, p in result.values()) != 4:
        raise ValueError("review test harness")
    return result


def tools(work, graph):
    root, = graph["roots"]
    version = {dep["extern_crate_name"]: graph["units"][dep["index"]]["pkg_id"].split("#")[-1]
               for dep in graph["units"][root]["dependencies"]}
    if version["zstd"] != "zstd@0.13.3" or version["twox_hash"] != "twox-hash@2.1.2":
        raise ValueError("unexpected dev graph")
    target = work / "build" / TARGET / "release"
    zstd, = target.glob("build/zstd/*/out/libzstd-*.rlib")
    xx, = target.glob("build/twox-hash/*/out/libtwox_hash-*.rlib")
    deps = sorted({p.parent for p in target.glob("build/*/*/out/*.rlib")})
    flags = ["rustc", "--target", TARGET, "-O"]
    search = [arg for path in deps for arg in ["-L", "dependency=" + str(path)]]
    peer = work / "peer"
    bridge = work / "libzstd.rlib"
    tests = work / "tests"
    subprocess.run([*flags, "--edition=2024", *search, "--extern", f"zstd={zstd}",
                    CASE / "peer.rs", "-o", peer], check=True)
    subprocess.run([*flags, "--edition=2024", "--crate-name=zstd", "--crate-type=rlib",
                    CASE / "test_dependency.rs", "-o", bridge], check=True)
    cfg = [arg for feature in cargo.FEATURES for arg in ("--cfg", f'feature="{feature}"')]
    subprocess.run([*flags, "--edition=2018", "--crate-name=ruzstd", "--test", *cfg,
                    "--extern", f"zstd={bridge}", "--extern", f"twox_hash={xx}",
                    work / "control/src/lib.rs", "-o", tests], check=True)
    return peer, tests


def baseline(work):
    original = cargo.checked()
    cargo.stage(original, original / "src", work / "control")
    program, graph = cargo.build(work / "control", work / "build", True)
    return program, graph


def exercise(work, harness, program, graph):
    directory = work / "control"
    methods_file = harness.with_name("ruzstd.tests.test-list")
    entries = methods(methods_file.read_text())
    peer, tests = tools(work, graph)
    if not set(TESTS) <= entries.keys() or not entries[cargo.EXPECTED_FAILURE][1]:
        raise ValueError("missing test or changed panic expectation")
    stamp = {path: digest(path) for path in (program, peer, tests, harness, methods_file)}
    previous = None
    for _ in range(2):
        run = subprocess.run([program, "--test-threads=1"], cwd=directory, capture_output=True,
                             text=True, timeout=300)
        expected = cargo.parse(run.returncode, run.stdout, True)
        if run.stderr or expected.keys() != entries.keys():
            raise ValueError("Cargo and Rattle test lists differ")
        calls = {}
        for name, (number, panics) in entries.items():
            command = [harness, number]
            if name in TESTS:
                control, reference = interact(peer, directory, [tests, "--exact", name, "--test-threads=1"],
                                              TESTS[name])
                if (control.returncode or f"test {name} ... ok\n".encode() not in control.stdout
                        or b"1 passed; 0 failed;" not in control.stdout):
                    raise ValueError(("Rust control failed", name, control.stdout[-500:]))
                result, calls[name] = interact(peer, directory, command, TESTS[name])
                if calls[name] != reference or result.returncode != 50:
                    raise ValueError(("different Rust zstd calls", name))
            else:
                result = subprocess.run(command, cwd=directory, capture_output=True, timeout=120)
                if panics and name != cargo.EXPECTED_FAILURE:
                    if result.returncode != -signal.SIGILL or not result.stderr.startswith(b"panicked at "):
                        raise ValueError(("unexpected panic result", name, result.returncode, result.stderr[:300]))
                elif result.returncode != 50 or result.stderr:
                    raise ValueError(("unexpected test result", name, result.returncode, result.stderr[:300]))
        if previous is not None and previous != calls:
            raise ValueError("nonrepeatable interop calls")
        previous = calls
        cargo.check_stage(cargo.checked() / "src", directory)
        if {p: digest(p) for p in stamp} != stamp:
            raise ValueError("upstream test binaries changed")
    stats = Counter("".join(TESTS.values()))
    print(json.dumps(dict(upstream=len(entries), repetitions=2, expected_failure=cargo.EXPECTED_FAILURE,
                          zstd_encode=stats["E"], zstd_decode=stats["D"], traces=previous,
                          harness=digest(harness), peer=digest(peer)), sort_keys=True), flush=True)
