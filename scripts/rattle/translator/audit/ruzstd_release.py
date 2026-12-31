"""Compare Bald's Zstd frame decisions and the complete translated dependency."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from compression import DECODE
import cpu
from measure import digest
from native_release import artifacts
from research import bazel, failures
from ruzstd_cases import cases, requests, validate
import ruzstd_inputs as upstream
from twox_release import consumer, diagnostics as checksum_diagnostics
from verified import WORKSPACE, tree_hash

REQUEST = "ruzstd@0.8.3"
FEATURES = ["default", "hash", "std"]
FIXTURES = {"abc.txt.zst", "z000089.zst", "z000089", "z000090.zst", "z000090"}


def client():
    code = DECODE.read_bytes()
    head = b"const ZSTD_SHARD_HEADER:"
    stop = b"/// Sizes are only a prediction."
    rule = b"ruzstd::decoding::FrameDecoder::new().decode_all(frame, bytes).ok() == Some(bytes.len())"
    if code.count(head) != 1 or code.count(stop) != 1 or code.count(rule) != 1:
        raise ValueError("review the current sharded decoder")
    chunk = code[code.index(head):code.index(stop)]
    if b"fn zstd_frame_len(" not in chunk or rule not in code[code.index(stop):code.index(b"fn deflate_piece(")]:
        raise ValueError("review the frame boundaries")
    return (Path(__file__).with_name("ruzstd_client.rs").read_bytes() + b"\n" + chunk
            + b"\nfn bald_shard(frame: &[u8], bytes: &mut [u8]) -> bool {\n    " + rule + b"\n}\n")


def inputs(run):
    original = upstream.checked()
    entry, folder, dep, expected, detector, simd = consumer(run, REQUEST, "ruzstd", original)
    if (not entry["package_id"].endswith("#" + REQUEST) or entry["edition"] != "2018"
            or entry["features"] != FEATURES or entry["test_dependencies"]
            or expected["ruzstd"]["original_sha256"] != upstream.SOURCE):
        raise ValueError("review the compression release unit")
    edits = entry["transformations"]
    rules = Counter(e.get("rule", e.get("kind")) for e in edits)
    if rules != {"relocate-input": 1, "embed-bytes": 5, "build cfg": 1,
                 "private mutable vector bounds": 1, "locked test metadata": 1}:
        raise ValueError(f"unexpected compression transformations {rules}")
    by_name = {e.get("rule", e.get("kind")): e for e in edits}
    cfg = by_name["build cfg"]
    if cfg["file"] != "decoding/ringbuffer.rs" or cfg["predicates"] != ['target_feature = "sse2"'] * 2:
        raise ValueError("review target feature handling in the ring buffer")
    doc = by_name["relocate-input"]
    if (doc["file"] != "lib.rs" or doc["input"] != "../Readme.md" or not doc["fixed_width_doc"]
            or doc["output"] != "__ri/0" or doc["sha256"] != digest(original / "Readme.md")
            or digest(folder / "src/__ri/0") != doc["sha256"]):
        raise ValueError("different crate documentation")
    missing = set(FIXTURES)
    for edit in edits:
        if edit.get("rule") != "embed-bytes":
            continue
        name = Path(edit["input"]).name
        asset = original / "decodecorpus_files" / name
        if (name not in missing or edit["input"] != f"../../decodecorpus_files/{name}"
                or edit["file"] != "tests/mod.rs" or edit["sha256"] != digest(asset)
                or edit["length"] != asset.stat().st_size or edit["macro"] != "include_bytes"):
            raise ValueError("review embedded compression test inputs")
        missing.remove(name)
    vector = by_name["private mutable vector bounds"]
    if len(vector["sites"]) != 9 or vector["tracked_references"]:
        raise ValueError("review compression buffer conversion")
    for mode, count, concrete in [("library", 2846, 51), ("test", 5189, 103)]:
        uses = vector[mode]
        if uses["calls"] != count or uses["conversions"] != 11 or uses["concrete"] != concrete:
            raise ValueError(f"changed vector use in {mode}")
    test = by_name["locked test metadata"]["test_graph"]
    if (test["dev_names"] != ["criterion", "rand", "zstd"] or test["features"] != FEATURES
            or test["package_id"] != entry["package_id"] or test["profile"] != entry["cargo_profile"]
            or test["normal_dependencies"] != ["twox_hash"] or test["lock_sha256"] != upstream.LOCK
            or test["manifest_sha256"] != upstream.MANIFEST or test["source_sha256"] != upstream.SOURCE
            or set(test["supplemental_test_dependencies"]) != set(test["dev_names"])):
        raise ValueError("review development dependencies")
    return entry["label"], folder, dep, expected, detector, simd, client()


def diagnostics(text, label, dep, detector):
    # Only name resolution for the external development crate can be
    # counted separately. Reject any other kind of build failure.
    actions = failures(text)
    checksums = []
    for block in re.split(r"(?m)(?=^ERROR:)", text):
        if not block.startswith("ERROR:") or block.startswith("ERROR: Build did NOT"):
            if any(line.startswith("error:") for line in block.splitlines()):
                raise ValueError("unattributed theorem diagnostics")
            continue
        target = re.search(r"Checking the theorem of (\S+) failed:", block)[1]
        if target not in (label + ":ruzstd", label + ":ruzstd.tests"):
            checksums.append(block)
            continue
        errors = [line for line in block.splitlines() if line.startswith("error:")]
        if len(errors) != actions[target]["errors"]:
            raise ValueError("incomplete proof diagnostics")
        for error in errors:
            if target.endswith(".tests"):
                if error != "error: nothing named `zstd` is in scope":
                    raise ValueError(f"unexpected test failure {error}")
            elif not error.endswith("has goals that proofs/ doesn't answer"):
                raise ValueError(f"unexpected library failure {error}")
    checksum = checksum_diagnostics(dep, detector, "".join(checksums)) if checksums else None
    return dict(library_theorem=False, actions={k.split(":")[-1]: v for k, v in actions.items()},
                checksum=checksum)


def proof(label, dep, detector, simd):
    bazel(simd)
    result = bazel(label, check=False)
    if result.returncode:
        return diagnostics(result.stderr, label, dep, detector)
    return dict(library_theorem=True)


def controls(folder, generated, expected, source):
    # Retain the release graph's Rust checksum implementation in both
    # controls so that a difference isolates the buffer and cfg rewrites.
    flags, _ = artifacts([REQUEST], ["ruzstd", "twox_hash"], expected=expected)
    start = flags.index("--extern")
    ext, root, another, dep = flags[start:]
    if (ext != "--extern" or another != ext or not root.startswith("ruzstd=")
            or not dep.startswith("twox_hash=") or flags[1] != "--edition=2024"):
        raise ValueError("unexpected release dependencies")
    stage = folder / "libruzstd.rlib"
    cfg = [arg for feature in FEATURES for arg in ("--cfg", f'feature="{feature}"')]
    subprocess.run([flags[0], "--edition=2018", *flags[2:start], "--crate-name", "ruzstd",
                    "--crate-type", "rlib", "-Cembed-bitcode=yes", *cfg,
                    "--extern", dep, generated / "src/lib.rs", "-o", stage], check=True)
    result = {}
    for name, library in [("cargo", root), ("staged", f"ruzstd={stage}")]:
        program = folder / name
        subprocess.run([*flags[:start], "--extern", library, "-", "-o", program], input=source, check=True)
        result[name] = program
    return result


def execute(program, data):
    with tempfile.TemporaryDirectory() as name:
        folder = Path(name)
        (folder / "requests.bin").write_bytes(data)
        run = subprocess.run([program], cwd=folder, capture_output=True, check=True, timeout=150)
        if (run.stdout or run.stderr or (folder / "requests.bin").read_bytes() != data
                or {p.name for p in folder.iterdir()} != {"requests.bin", "answers.bin"}):
            raise ValueError(f"unexpected frame program output {program}")
        return (folder / "answers.bin").read_bytes()


def main(run):
    checked = inputs(run)
    label, generated, dep, expected, detector, simd, source = checked
    evidence = proof(label, dep, detector, simd)
    samples = list(cases())
    data = requests(samples)
    with (tempfile.TemporaryDirectory() as work,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="frames_") as name):
        stage = Path(name)
        programs = controls(Path(work), generated, expected, source)
        programs["rattle"] = cpu.translated(stage, label, source, False) / "queries"
        hashes = {k: digest(v) for k, v in programs.items()}
        reference = None
        for _ in range(2):
            for key, program in programs.items():
                output = execute(program, data)
                if reference is None:
                    observations = validate(samples, output)
                    reference = output
                elif output != reference:
                    validate(samples, output)
                    raise ValueError(f"different encoded output in {key}")
        if hashes != {k: digest(v) for k, v in programs.items()}:
            raise ValueError("frame executable changed")
        stamp = tree_hash(stage)
    if inputs(run) != checked:
        raise ValueError("frame inputs changed")
    print(json.dumps(dict(**evidence, label=label, hash_library=dep, cases=len(samples),
                          repetitions=2, operations=observations, binaries=hashes,
                          runtime_build=stamp, execution="UNPROVED", source=sha256(source).hexdigest(),
                          requests=sha256(data).hexdigest(), request_bytes=len(data),
                          output=sha256(reference).hexdigest(), output_bytes=len(reference))))


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
