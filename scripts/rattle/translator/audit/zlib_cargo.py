"""Run zlib-rs's locked unit tests and record real development dependency calls."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess

from adler_combine import FEATURES, REQUEST
from measure import digest
from verified import TARGET, tree_hash
import zlib_test_source as source

LOCK = "e441646fc83e962ffe2bdd537840570bd4ac7e3999afab80f515f409ecb8bb0b"
MANIFEST = "f3c4fe62fa4d2fe051cc7495b2d53d90e6252294636708fb92c1e086d433b13e"
TESTS = "0fa3f2efce3162e717710ac95d2dc793d02ddb1abe263ce1ef79063ebea8c9a9"
CONFIG = "arbitrary_configurations"
PANIC = "crc32::test::crc32_fold_oob"
REUSE = "stable::test::reuse_after_error"
DIAGNOSTIC = 'msg = "incorrect data check\\0"\n'
VALID = "crc32::fold_boundaries::valid_calls"
SHORT = "crc32::fold_boundaries::too_short"
UNEVEN = "crc32::fold_boundaries::unequal_lengths"
ADDED = {CONFIG, VALID, SHORT, UNEVEN}
TRAPS = {
    SHORT: ("252:9", "assertion failed: src.len() >= 31 || !first"),
    PANIC: ("257:9", "assertion failed: src.len() >= 64 || !first"),
    UNEVEN: ("260:13", "assertion `left == right` failed: dst and src must be the same length\n  left: 16\n right: 17"),
}
DEPS = {
    "crc32fast": ("crc32fast@1.4.2", ["default", "std"]),
    "quickcheck": ("quickcheck@1.0.3", []),
    "memoffset": ("memoffset@0.9.1", ["default"]),
}
ENV = dict(os.environ, QUICKCHECK_TESTS="100", QUICKCHECK_MAX_TESTS="100", QUICKCHECK_MIN_TESTS_PASSED="100",
           QUICKCHECK_GENERATOR_SIZE="100", RUST_BACKTRACE="0", RUSTC_BOOTSTRAP="1", CARGO_INCREMENTAL="0")


def build(work, name, manifest, src, record=False):
    folder = work / name
    folder.mkdir()
    source.controls(folder, src, manifest, record)
    if (digest(folder / "Cargo.lock") != LOCK or digest(folder / "Cargo.toml") != MANIFEST
            or (not record and tree_hash(src) != tree_hash(folder / "src"))):
        raise ValueError("zlib-rs upstream test graph or source changed")
    stamp = tree_hash(folder)
    target = work / (name + "_build")
    args = ["cargo", "test", "--offline", "--locked", "--lib", "--target", TARGET, "-j2", "--release",
            "--manifest-path", folder / "Cargo.toml", "--no-default-features", "--features", ",".join(FEATURES),
            "--target-dir", target]
    graph = json.loads(subprocess.check_output([*args, "-Zunstable-options", "--unit-graph"], cwd=folder, env=ENV))
    root, = graph["roots"]
    unit = graph["units"][root]
    if (unit["target"]["src_path"] != str(folder / "src/lib.rs") or unit["features"] != FEATURES
            or unit["mode"] != "test" or unit["profile"]["debug_assertions"] or unit["profile"]["overflow_checks"]
            or unit["profile"]["opt_level"] != "3" or unit["target"]["edition"] != "2021"
            or not unit["pkg_id"].endswith("#" + REQUEST) or unit["platform"] != TARGET):
        raise ValueError(("unexpected test build", unit))
    deps = {edge["extern_crate_name"]: graph["units"][edge["index"]] for edge in unit["dependencies"]}
    if (len(unit["dependencies"]) != len(DEPS) or set(deps) != set(DEPS)
            or any(not deps[dep]["pkg_id"].endswith("#" + name) or deps[dep]["features"] != features
                   for dep, (name, features) in DEPS.items())):
        raise ValueError("unexpected test-only packages")
    result = subprocess.run([*args, "--no-run", "--message-format=json-render-diagnostics"],
                            env=ENV, cwd=folder, capture_output=True)
    if result.returncode:
        raise RuntimeError(result.stderr.decode(errors="replace")[-3600:])
    test, = [item for item in map(json.loads, result.stdout.splitlines())
             if item["reason"] == "compiler-artifact" and item["executable"]]
    exe = Path(test["executable"])
    if (test["package_id"] != unit["pkg_id"] or not test["profile"]["test"] or test["fresh"]
            or test["target"]["src_path"] != str(folder / "src/lib.rs") or not exe.is_relative_to(target)
            or tree_hash(folder) != stamp):
        raise ValueError("the locked test build changed")
    return exe, Path(deps["quickcheck"]["target"]["src_path"])


def names(tests, panic, extra):
    expected = sorted(name for name in tests if name not in ADDED)
    traps = sorted(TRAPS) if extra else [PANIC]
    if (len(expected) != 86 or len(set(tests)) != len(tests) or sorted(panic) != traps
            or set(tests) & ADDED != (ADDED if extra else set())
            or sha256("\n".join(expected).encode()).hexdigest() != TESTS):
        raise ValueError(("review upstream test names", sorted(tests), panic))
    return sorted(tests)


def run(exe, cwd, *args):
    result = subprocess.run([exe, "--test-threads=1", "--nocapture", *args], cwd=cwd, env=ENV,
                            capture_output=True, timeout=90, text=True)
    tests = re.findall(r"(?m)^test (\S+)( - should panic)? \.\.\. ok$", result.stdout)
    count = len(tests)
    panic = [name for name, expected in tests if expected]
    stderr = result.stderr
    if panic:
        name, = panic
        line, message = TRAPS[name]
        match = re.match(r"\nthread '" + name + r"' \(\d+\) panicked at src/crc32/pclmulqdq\.rs:" + line + r":\n"
                         + re.escape(message) + r"\nnote: run with `RUST_BACKTRACE=1` environment variable"
                         r" to display a backtrace\n", stderr)
        if not match:
            raise ValueError(("missing native fold assertion", stderr[:800]))
        stderr = stderr[match.end():]
    expected = "[src/inflate.rs:1846:9] " + DIAGNOSTIC if any(name == REUSE for name, _ in tests) else ""
    if (result.returncode or not count or stderr != expected
            or f"{count} passed; 0 failed; 0 ignored; 0 measured;" not in result.stdout):
        raise RuntimeError(("upstream test failure", result.returncode, result.stdout[-800:], result.stderr[:800]))
    return [name for name, _ in tests], panic


def reference(work, original, control):
    common = None
    for name, src in [("original", original), ("staged", control), ("record", control)]:
        exe, quick = build(work, name, original.parent, src, name == "record")
        if common is not None and common != quick:
            raise ValueError("upstream QuickCheck source changed")
        common = quick
        stamp = digest(exe)
        if name != "record":
            for _ in range(2):
                names(*run(exe, work), False)
            print(name, "86 passed twice", stamp, flush=True)
        else:
            raw = subprocess.check_output([exe, "--list"], env=ENV, cwd=work, text=True)
            tests = names(re.findall(r"(?m)^(\S+): test$", raw), list(TRAPS), True)
            for test in tests:
                folder = work / "traces" / test
                folder.mkdir(parents=True)
                if run(exe, folder, "--exact", test) != ([test], [test] if test in TRAPS else []):
                    raise ValueError(("wrong recorded test", test))
            print("recorded 86 upstream tests and four additional checks", stamp, flush=True)
        if digest(exe) != stamp:
            raise ValueError("test executable changed")
    return tests, common
