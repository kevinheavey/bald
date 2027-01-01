"""Strict native Rattle proof trials for ownership and initialization.

These are separate from automated Rust-dialect translation. Never run a
negative image. Each mutation must fail the proof of its own component.
"""
import argparse
from dataclasses import dataclass
from pathlib import Path
import shutil
import subprocess
import tempfile

from measure import digest
from research import bazel, failures
from verified import ROOT, WORKSPACE, tree_hash


@dataclass(frozen=True)
class Proof:
    package: Path
    driver: Path
    library: str
    expected: bytes
    mutations: tuple


CASES = {
    "slots": Proof(ROOT / "audit/slot_prefix", ROOT / "fixtures/reach/slot_prefix.rs", "prefix_pair", b"pairs 32\n", (
        ("finish(storage, 2)", "finish(storage, 3)", "pair"),
        ("second { right.new ≡ Some b }", "second { right.new ≡ Some a }", "write_two"),
    )),
    "ranges": Proof(ROOT / "audit/move_slots", ROOT / "fixtures/reach/move_slots.rs", "move_slots",
                    b"range pairs 32\n", (
        ("slot::move_from(output, live)", "slot::move_from(live, output)", "move_part"),
        ("two_ranges(prefix, front, back)", "two_ranges(prefix, back, front)", "flatten"),
    )),
    "parts": Proof(ROOT / "audit/raw_parts", ROOT / "fixtures/reach/raw_roundtrip.rs", "raw_roundtrip", b"buffers 137\n", (
        ("(base.as_ptr(), len, capacity)", "(base.as_ptr(), capacity, len)", "transfer"),
        ("from_raw_parts(buffer, len, capacity)", "from_raw_parts(buffer, capacity, len)", "roundtrip"),
    )),
}


def check_source(proof):
    if proof.library == "raw_roundtrip":
        generated = (ROOT / "src/initialized/parts.rs").read_text()
        native = (proof.package / "src/lib.rt").read_text()
        body = generated[generated.index("let (base, len, capacity)"):generated.index("\n    }")]
        lines = [line.strip().replace("self.into_parts()", "values.into_parts()") for line in body.splitlines()]
        if len(lines) != 2 or native.count("\n    ".join(lines)) != 1:
            raise ValueError("different transfer implementation")
    return tree_hash(proof.package), digest(proof.driver)


def reference(tmp, proof):
    lib = tmp / f"lib{proof.library}.rlib"
    image = tmp / "reference"
    compiler = ["rustc", "--edition=2024", "-O", "-Dwarnings"]
    subprocess.run([*compiler, "--crate-name", proof.library, "--crate-type=rlib",
                    proof.package / "reference.rs", "-o", lib], check=True)
    subprocess.run([*compiler, "--extern", f"{proof.library}={lib}", proof.driver, "-o", image], check=True)
    return run(image, proof.expected)


def run(image, expected):
    sha = digest(image)
    result = subprocess.run([image], timeout=90, capture_output=True)
    if result.returncode or result.stdout != expected or result.stderr or sha != digest(image):
        raise ValueError(result)
    return result.stdout


def reject(proof, folder, label, old, new, goal):
    shutil.copytree(proof.package, folder)
    file = folder / "src/lib.rt"
    src = file.read_text()
    if src.count(old) != 1:
        raise ValueError("missing control site")
    file.write_text(src.replace(old, new))
    stamp = tree_hash(folder)
    result = bazel(label, check=False)
    if not result.returncode or tree_hash(folder) != stamp or goal not in result.stderr:
        raise ValueError(result.stderr)
    if set(failures(result.stderr)) != {label}:
        raise ValueError(result.stderr)
    print("proof rejected", new, flush=True)


def audit(proof):
    original = check_source(proof)
    with (tempfile.TemporaryDirectory() as tmp,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="proof_write_") as workspace):
        rust = reference(Path(tmp), proof)
        root = Path(workspace)
        label = "//" + root.name
        shutil.copytree(proof.package, root / "proof")
        client = root / "client"
        (client / "src").mkdir(parents=True)
        shutil.copyfile(proof.driver, client / "src/main.rs")
        (client / "BUILD.bazel").write_text(
            'load("//bazel:rules.bzl", "rattle_binary")\n'
            'rattle_binary(name="trial", crate_edition="2024", const_eval=True, debug_assertions=False, '
            'o3=True, proved=True, fallback=False, deps=["//library/std", '
            f'"{label}/proof:{proof.library}"])\n')
        before = tree_hash(root)
        build = bazel(label + "/client:trial", check=False)
        if build.returncode:
            raise ValueError(build.stdout + build.stderr)
        binary = WORKSPACE / "bazel-bin" / root.name / "client/trial"
        if (digest(binary) != digest(binary.with_suffix(".verdict")) or binary.with_suffix(".unproved").exists()
                or run(binary, rust) != rust or before != tree_hash(root)):
            raise ValueError("verdict, client or inputs changed")
        print("strict", proof.library, before, digest(binary), flush=True)
        for i, mutation in enumerate(proof.mutations):
            reject(proof, root / f"fault{i}", f"{label}/fault{i}:{proof.library}", *mutation)
    if original != check_source(proof):
        raise ValueError("proof inputs changed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--case", choices=CASES, action="append")
    for key in parser.parse_args().case or CASES:
        audit(CASES[key])
