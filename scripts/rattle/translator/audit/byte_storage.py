"""Run the unchanged storage control on Rust and stock Rattle without a translator or any external libraries."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile

import byte_mir
import byte_strings
import research
from verified import ROOT, TARGET, WORKSPACE, tree_hash

SOURCE = ROOT / "fixtures/byte_storage.rs"
FIELDS = ("label", "length", "same_address", "independent_address_equal", "to_vec", "box_to_vec",
          "cow_into_owned", "cow_to_mut", "cow_clone")


def differences(reference, result):
    """Never discard a pointer comparison, even if both lengths are zero."""
    expected = reference.decode("ascii").splitlines(keepends=True)
    actual = result.decode("ascii").splitlines(keepends=True)
    if len(expected) != 21 or len(actual) != len(expected):
        raise ValueError("unexpected storage coverage")
    changes = []
    for left, right in zip(expected, actual):
        if not left.endswith("\n") or not right.endswith("\n"):
            raise ValueError("incomplete storage observation")
        a = left.removesuffix("\n").split(" ")
        b = right.removesuffix("\n").split(" ")
        if len(a) != len(FIELDS) or len(b) != len(a) or a[:2] != b[:2]:
            raise ValueError("different storage inputs")
        edits = {k: [i, j] for k, i, j in zip(FIELDS, a, b) if i != j}
        if edits:
            changes.append(dict(case=a[0], length=int(a[1]), rust_and_rattle=edits))
    if bool(changes) != (reference != result):
        raise ValueError("unreported storage difference")
    return changes


def twice(path):
    stamp = sha256(path.read_bytes()).hexdigest()
    records = []
    for _ in range(2):
        with tempfile.TemporaryDirectory() as tmp:
            out = subprocess.run([path], cwd=tmp, capture_output=True, check=True, timeout=60)
            if out.stderr or list(Path(tmp).iterdir()):
                raise ValueError("unexpected storage diagnostics or files")
            records.append(out.stdout)
    if records[0] != records[1] or sha256(path.read_bytes()).hexdigest() != stamp:
        raise ValueError("unstable storage run")
    return records[0], stamp


def compare(native):
    compiler = WORKSPACE / "build/rattle"
    original = SOURCE.read_bytes()
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "byte_storage"
        subprocess.run(["rustc", "--edition", "2024", "--target", TARGET, "-O", SOURCE, "-o", path], check=True)
        rust, image = twice(path)
    print(json.dumps(dict(source=sha256(original).hexdigest(), rust=image, stdout=sha256(rust).hexdigest())),
          flush=True)
    with tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="byte_control_") as temp:
        folder = Path(temp)
        if native:
            # There is no CPU detector or other foreign code here. Ask
            # for an ordinary verdict on a freestanding Rattle binary.
            path, verdict = research.binary(folder, "byte_storage", original, [])
            data, image = twice(path)
            marker = path.with_suffix(".verdict" if verdict else ".unproved")
            if path.read_bytes() != marker.read_bytes():
                raise ValueError("storage executable differs from its marker")
            changes = differences(rust, data)
            print(json.dumps(dict(native=True, mixed=False, executable=image, verdict=verdict, changes=changes)))
        else:
            crate = byte_strings.driver_library(folder, "byte_storage", original, [])
            info = byte_mir.frontend(crate, {})
            changes = []
            for seed in (0, 1, 123):
                out = byte_mir.transcript(crate, {}, compiler, seed)
                if out.stderr:
                    raise ValueError("unexpected storage interpreter diagnostics")
                diff = differences(rust, out.stdout)
                changes.extend(diff)
                print(json.dumps(dict(native=False, verdict=False, result=0, seed=seed, changes=diff)), flush=True)
            if (tree_hash(crate) != info["inputs"] or byte_mir.files(crate, {}) != info["outputs"]
                    or sha256(compiler.read_bytes()).hexdigest() != info["compiler"]):
                raise ValueError("storage interpreter inputs changed")
            print(json.dumps(info))
        if SOURCE.read_bytes() != original:
            raise ValueError("storage fixture changed")
        if changes:
            raise ValueError("stock storage observations differ from Rust")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native", action="store_true", help="run an O3 executable instead of the MIR interpreter")
    compare(parser.parse_args().native)
