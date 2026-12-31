"""Run the same translated RELR workload on Bald's real worker pool."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from bridge import prepare
from measure import digest, measure
from native_release import build
from research import bazel
from verified import ROOT, WORKSPACE, generation, package, tree_hash

CASE = ROOT / "audit/parallel"
LIB = "bald-elf-relr"
COUNT = "4096"
OUTPUT = b"4096 RELR jobs 13989236064003077677\n"


def callbacks(root):
    meta = json.loads((root / "native.json").read_bytes())
    label = f"//{root.name}:scheduler"
    stamp = tree_hash(root)
    strict = bazel(label, check=False)
    refusal = [line for line in strict.stderr.splitlines() if line.startswith("error: ")]
    actions = [line for line in strict.stderr.splitlines() if line.startswith("ERROR: ")
               and line != "ERROR: Build did NOT complete successfully"]
    # Do not treat arbitrary compile, proof or link failures as a verdict
    # refusal. In particular the callback body still has to pass the prover.
    if (not meta["native"]["callbacks"] or not strict.returncode or len(refusal) != 3
            or len(actions) != 1 or "Checking the verdict of " + label not in actions[0]
            or any(sum(reason in line for line in refusal) != 1 for reason in (
                "a pointer to a C function has no contract",
                "`scheduler::schedule`, since a proof would pick the contract",
                "`scheduler::relocate`, since foreign code may call it"))):
        raise ValueError(strict.stderr)
    outputs = WORKSPACE / "bazel-bin" / root.name
    if not (outputs / "scheduler.crate.theorem").is_file() or (outputs / "scheduler.verdict").exists():
        raise ValueError("unexpected proof status")
    print("stock verdict refused", refusal, flush=True)
    runtime = "scheduler_runtime"
    run = bazel(f"//{root.name}:{runtime}", check=False)
    if run.returncode:
        raise RuntimeError(run.stderr)
    if (tree_hash(root) != stamp or digest(outputs / "checked/libhost.so") != meta["binary"]
            or not (outputs / f"{runtime}.unproved").is_file() or (outputs / f"{runtime}.verdict").exists()):
        raise ValueError("unexpected runtime inputs or outputs")
    return outputs / runtime


def controls(root, cargo):
    args, _, _ = cargo
    programs = {}
    for kind, source, extra in [
        ("original", "mod host; use host::scheduler_run as schedule;", []),
        ("rust_abi", "mod bridge; use bridge::schedule;",
         ["-L", f"native={root}", "-C", "link-arg=-Wl,-rpath,$ORIGIN"]),
    ]:
        src = root / f"{kind}.rs"
        src.write_text(source + "\n" + (CASE / "main.rt").read_text())
        path = root / kind
        subprocess.run([*args, *extra, src, "-o", path], check=True)
        programs[kind] = path
    return programs


def exercise(run, root):
    before = tree_hash(CASE)
    unit = generation(run, [LIB])[LIB]
    if (CASE / "client.bazel").read_text().count('"' + unit["label"] + '"') != 2:
        raise ValueError("the reviewed client needs a fresh translated RELR dependency")
    cargo = build(["bald-par", LIB], ["bald_par", "rayon", "bald_elf_relr"])
    observed = cargo[1]["bald_elf_relr"]
    if observed["package_id"] != unit["package_id"] or sorted(observed["features"]) != unit["features"]:
        raise ValueError("different RELR source or features")
    header = prepare(CASE, root, cargo)
    (root / "src").mkdir()
    (root / "src/main.rt").write_text(header + (CASE / "main.rt").read_text())
    unproved = callbacks(root)
    programs = controls(root, cargo)
    programs["rattle_unproved"] = unproved
    for name, path in programs.items():
        for invalid in [["0", COUNT], ["5", COUNT], ["2", "3"], ["2", "131076"]]:
            result = subprocess.run([path, *invalid], check=True, capture_output=True, timeout=20)
            if result.stdout != f"{invalid[1]} RELR jobs 0\n".encode() or result.stderr:
                raise ValueError((name, result))
    for n in [1, 2, 4]:
        for trace in [True, False]:
            args = [str(n), COUNT] + (["trace"] if trace else [])
            measure(programs, OUTPUT, args=args, workers=n)
    package(unit["label"], "bald_elf_relr")
    if tree_hash(CASE) != before:
        raise ValueError("client changed during measurement")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="scheduler_", dir=WORKSPACE) as tmp:
        exercise(Path(sys.argv[1]), Path(tmp))
