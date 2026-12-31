"""Reproduce both the selected test failure and the separate upstream test run."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import native_compression as native
from verified import TARGET, release_probe, tree_hash

EXPECTED = ["tests::test_" + test for test in ("cctx_cycle", "checksum", "context_poisoned_by_an_error",
                                               "dictionary", "poison_tracking", "simple_cycle", "writebuf")]


def outcome(text):
    tests = re.findall(r"(?m)^test (\S+) \.\.\. (\S+)$", text)
    if (tests != [(name, "ok") for name in EXPECTED]
            or "7 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out;" not in text):
        raise ValueError(f"unexpected upstream test result\n{text[-700:]}")
    return [name for name, _ in tests]


def failure(messages, unit, evidence):
    # Compare the call, definition and feature gate against the original
    # diagnostic saved in the translator report, including source lines.
    msg, = [m for m in messages if m["reason"] == "compiler-message" and m["message"]["level"] == "error"]
    err = msg["message"]
    call, = err["spans"]
    note, = err["children"]
    gate, definition = note["spans"]
    lib = Path(unit["target"]["src_path"])

    def source(s):
        path = Path(s["file_name"])
        return path if path.is_absolute() else lib.parent.parent / path

    def span(s):
        if s["expansion"] or s["line_start"] != s["line_end"]:
            raise ValueError("unexpected expansion at the gated call")
        return dict(line=s["line_start"], column=s["column_start"], end=s["column_end"],
                    label=s["label"], text=s["text"])

    if (msg["package_id"] != unit["pkg_id"] or msg["target"] != unit["target"]
            or err["code"]["code"] != "E0425" or err["message"] != evidence["message"]
            or note["message"] != "found an item that was configured out"
            or call["is_primary"] is not True or gate["is_primary"] is not False or definition["is_primary"] is not True
            or evidence["file"] != "tests.rs" or source(call) != lib.with_name("tests.rs")
            or any(source(s) != lib for s in (gate, definition))
            or any(span(s) != evidence[k] for k, s in [("call", call), ("gate", gate), ("definition", definition)])):
        raise ValueError("selected test failure changed")


def check(root, target, provider, evidence, supplemental):
    witness = evidence["supplemental_feature"]
    features = witness["test_features"] if supplemental else evidence["features"]
    args = ["cargo", "test", "--locked", "--offline", "--lib", "--release", "--no-run", "--target", TARGET,
            "--no-default-features", "--features", ",".join(features), "--target-dir", target, "-j2"]
    env = dict(os.environ, RUSTC_BOOTSTRAP="1", CARGO_INCREMENTAL="0", CARGO_PROFILE_RELEASE_DEBUG="0")
    graph = json.loads(subprocess.check_output([*args, "-Zunstable-options", "--unit-graph"], cwd=root, env=env))
    index, = graph["roots"]
    unit = graph["units"][index]
    edges = {x["extern_crate_name"]: graph["units"][x["index"]] for x in unit["dependencies"]}
    syslib = edges["zstd_sys"]
    if (len(unit["dependencies"]) != 2 or set(edges) != {"build_script_build", "zstd_sys"}
            or unit["mode"] != "test" or not unit["pkg_id"].endswith("#" + native.VERSIONS["zstd_safe"])
            or unit["target"]["src_path"] != str(root / "src/lib.rs")
            or syslib["pkg_id"] != evidence["test_binding"]["package_id"]
            or syslib["target"]["src_path"] != str(provider / "lib.rs")
            or any(u["features"] != features or u["platform"] != TARGET or u["profile"]["name"] != "release"
                   or u["profile"]["debug_assertions"] for u in (unit, syslib))):
        raise ValueError("different Cargo test inputs")
    proc = subprocess.run([*args, "--message-format=json"], cwd=root, env=env, stdout=subprocess.PIPE)
    messages = list(map(json.loads, proc.stdout.splitlines()))
    artifacts = [m for m in messages if m["reason"] == "compiler-artifact" and m["executable"]]
    if (messages[-1] != dict(reason="build-finished", success=supplemental)
            or len(artifacts) != int(supplemental) or proc.returncode != (0 if supplemental else 101)):
        raise ValueError(f"unexpected upstream build status {proc.returncode} with {features}")
    if supplemental:
        exe = Path(artifacts[0]["executable"])
        if (artifacts[0]["fresh"] or artifacts[0]["package_id"] != unit["pkg_id"]
                or not artifacts[0]["profile"]["test"] or not exe.is_relative_to(target)):
            raise ValueError("missing fresh test binary")
        for _ in range(2):
            outcome(subprocess.check_output([exe, "--test-threads=1", "--color=never"], text=True, cwd=root))
    else:
        failure(messages, unit, witness["diagnostic"])
    normalized = json.dumps(graph, sort_keys=True).replace(str(root), "$ROOT")
    return sha256(normalized.encode()).hexdigest()


def run(report):
    original, staged, _, info = native.inputs(report, "zstd_safe")
    _, read = release_probe(report, native.VERSIONS["zstd_safe"])
    edits = read("plan.json")["packages"]["zstd_safe"]["transformations"]
    evidence = edits[4]["test_graph"]
    baseline = original["zstd_safe"].parent
    hashes = {}
    with tempfile.TemporaryDirectory() as folder:
        for name, src in [("original", original["zstd_safe"]), ("generated", staged["zstd_safe"])]:
            root = Path(folder) / name / baseline.name
            root.mkdir(parents=True)
            for file in ("Cargo.toml", "Cargo.lock", "build.rs"):
                shutil.copyfile(baseline / file, root / file)
            shutil.copytree(src, root / "src")
            stamp = tree_hash(root)
            for mode in ("selected", "supplemental"):
                digest = check(root, root.parent / mode, original["zstd_sys"], evidence, mode == "supplemental")
                if digest != hashes.setdefault(mode, digest) or tree_hash(root) != stamp:
                    raise ValueError("test input or unit graph changed")
    if native.inputs(report, "zstd_safe")[-1] != info:
        raise ValueError("release inputs changed")
    print(json.dumps(dict(unit_graphs=hashes, selected="blocked (E0425)", supplemental=EXPECTED,
                          features=evidence["supplemental_feature"]["test_features"],
                          runs_per_rust_source=2, provider="original upstream locked dependency")))


if __name__ == "__main__":
    run(Path(sys.argv[1]).resolve(strict=True))
