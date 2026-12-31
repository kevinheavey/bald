"""Run both Rust source trees against the upstream test lock and corpus.

The published test lock selects a different hash version from Bald.
These tests check the translation separately from the linker release.
"""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from measure import digest
from ruzstd_inputs import INPUTS, LOCK, MANIFEST, checked
from ruzstd_release import FEATURES, REQUEST, inputs
from verified import TARGET, tree_hash

EXPECTED_FAILURE = "bit_io::bit_writer::tests::catches_dirty_upper_bits"


def stage(package, source, folder):
    folder.mkdir()
    for name in ("Cargo.toml", "Cargo.lock", "Readme.md"):
        shutil.copyfile(package / name, folder / name)
    for name in INPUTS:
        shutil.copytree(package / name, folder / name)
    shutil.copytree(source, folder / "src")
    check_stage(source, folder)


def check_stage(source, folder):
    if (tree_hash(source) != tree_hash(folder / "src")
            or digest(folder / "Cargo.toml") != MANIFEST or digest(folder / "Cargo.lock") != LOCK
            or any(tree_hash(folder / name) != stamp for name, stamp in INPUTS.items())
            or (folder / "local_corpus_files").exists()):
        raise ValueError("staged library, corpus or test lock changed")


def build(folder, target, release):
    env = dict(os.environ, CARGO_INCREMENTAL="0", CARGO_PROFILE_DEV_DEBUG="0", RUSTC_BOOTSTRAP="1")
    args = ["cargo", "test", "--offline", "--locked", "--lib", "--target", TARGET, "-j2",
            "--manifest-path", folder / "Cargo.toml", "--no-default-features",
            "--features", ",".join(FEATURES), "--target-dir", target]
    if release:
        args.append("--release")
    graph = json.loads(subprocess.check_output([*args, "-Zunstable-options", "--unit-graph"], env=env))
    root, = graph["roots"]
    unit = graph["units"][root]
    if (unit["target"]["src_path"] != str(folder / "src/lib.rs") or unit["features"] != FEATURES
            or unit["mode"] != "test" or unit["profile"]["debug_assertions"] == release
            or not unit["pkg_id"].endswith("#" + REQUEST) or unit["platform"] != TARGET):
        raise ValueError(f"unexpected test build {unit}")
    dep, = [edge["index"] for edge in unit["dependencies"] if edge["extern_crate_name"] == "twox_hash"]
    if not graph["units"][dep]["pkg_id"].endswith("#twox-hash@2.1.2"):
        raise ValueError("unexpected upstream test dependency")
    result = subprocess.check_output([*args, "--no-run", "--message-format=json-render-diagnostics"], env=env)
    test, = [item for item in map(json.loads, result.splitlines())
             if item["reason"] == "compiler-artifact" and item["executable"]]
    exe = Path(test["executable"])
    if (test["package_id"] != unit["pkg_id"] or not test["profile"]["test"] or test["fresh"]
            or test["target"]["src_path"] != str(folder / "src/lib.rs") or not exe.is_relative_to(target)):
        raise ValueError("did not build the selected library tests")
    unit["target"]["src_path"] = "src/lib.rs"
    unit["pkg_id"] = REQUEST
    return exe, graph


def parse(code, text, release):
    tests = re.findall(r"(?m)^test (\S+) \.\.\. (ok|FAILED)$", text.replace(" - should panic", ""))
    failed = [name for name, status in tests if status == "FAILED"]
    n = int(release)
    if (len(tests) != 62 or len(dict(tests)) != 62 or code != n * 101
            or failed != ([EXPECTED_FAILURE] if release else [])
            or f"{62 - n} passed; {n} failed; 0 ignored; 0 measured; 0 filtered out;" not in text
            or (release and text.count("test did not panic as expected at src/bit_io/bit_writer.rs:") != 1)):
        raise ValueError(f"unexpected upstream test result {code} {failed}\n{text[-700:]}")
    return dict(tests)


def trial(sources, release):
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        baseline = None
        binaries = {}
        for key, source in sources.items():
            folder = root / key
            stage(checked(), source, folder)
            program, graph = build(folder, root / "build", release)
            binaries[key] = digest(program)
            for _ in range(2):
                result = subprocess.run([program, "--test-threads=1"], cwd=folder, text=True,
                                        capture_output=True, timeout=300)
                tests = parse(result.returncode, result.stdout, release)
                if result.stderr or binaries[key] != digest(program):
                    raise ValueError("unexpected test output or changed executable")
                if baseline is None:
                    baseline = graph, tests
                elif baseline != (graph, tests):
                    raise ValueError("different unit graphs or test results")
                check_stage(source, folder)
        return dict(binaries=binaries, tests=len(tests), repetitions=2, mode="release" if release else "debug",
                    failures=[name for name, status in tests.items() if status == "FAILED"],
                    graph=sha256(json.dumps(graph, sort_keys=True).encode()).hexdigest())


def main(run):
    selected = inputs(run)
    sources = {"control": checked() / "src", "staged": selected[1] / "src"}
    results = [trial(sources, mode) for mode in (False, True)]
    if selected != inputs(run):
        raise ValueError("test inputs changed")
    print(json.dumps(results))


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
