"""Prove a caller of the published helper and reject two broken contracts."""
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess

from research import bazel
from verified import ROOT, WORKSPACE, package, tree_hash


SOURCE = Path(__file__).with_suffix(".rt")
TACTIC = "pub from Rattle.core.specs.Lemmas.Auto use auto as default_tactic\n"


def check_library(info):
    root = package(info["library"], "rt_slice_ptr")
    common = ROOT / "src/slice_start"
    local = ROOT / "src/slice_ptr"
    inputs = {"src/__rattle_slice_start.rt": (common / "start.rt").read_bytes(),
              "proofs/SliceStart.antt": (common / "SliceStart.antt").read_bytes().replace(
                  b"Rattle.TRANSLATED.", b"Rattle.rt_slice_ptr."),
              "LICENSE": (common / "LICENSE").read_bytes()}
    inputs.update({"src/" + f.name: f.read_bytes() for f in local.glob("*.rt")})
    for directory in ("proofs", "specs"):
        inputs.update({f"{directory}/{f.name}": f.read_bytes()
                       for f in (local / directory).glob("*.antt")})
    found = {str(f.relative_to(root)) for f in root.rglob("*") if f.is_file()}
    if (found != set(inputs) | {"BUILD.bazel"}
            or any((root / f).read_bytes() != data for f, data in inputs.items())
            or {f: sha256(b).hexdigest() for f, b in inputs.items()} != info["files_sha256"]
            or sha256((local / "alias.rs").read_bytes()).hexdigest() != info["reference_sha256"]):
        raise ValueError("slice helper, proofs or Rust alias do not match the translator")
    return root


def reject(target, file, old, wrong, diagnostics):
    source = file.read_text()
    if source.count(old) != 1:
        raise ValueError(("changed control", file))
    try:
        file.write_text(source.replace(old, wrong))
        result = bazel(target, check=False)
        if (result.returncode != 1 or f"Checking the theorem of {target}:" not in result.stderr
                or "found 1 error\n" not in result.stderr
                or any(s not in result.stderr for s in diagnostics)):
            raise ValueError(("expected proof rejection", target, result.stderr))
    finally:
        file.write_text(source)


def verify(folder, helper):
    library = package(helper, "rt_slice_ptr")
    client = folder / "slice_contract"
    (client / "src").mkdir(parents=True)
    (client / "proofs").mkdir()
    code = client / "src/main.rt"
    shutil.copyfile(SOURCE, code)
    (client / "proofs/Lib.antt").write_text(TACTIC)
    (client / "BUILD.bazel").write_text(
        'load("//bazel:rules.bzl", "rattle_binary")\n'
        'rattle_binary(name="slice_contract", crate_edition="2024", const_eval=True, '
        'debug_assertions=False, o3=True, fallback=False, proved=True, '
        f'deps=["//library/std", "{helper}"])\n')
    label = f"//{folder.name}/{client.name}"
    program = WORKSPACE / "bazel-bin" / folder.name / client.name / client.name
    bazel(helper)
    stamp = tree_hash(client)
    bazel(label)
    verdict = program.with_suffix(".verdict").read_bytes()
    if not verdict or verdict != program.read_bytes():
        raise ValueError("slice contract verdict mismatch")
    for _ in range(2):
        result = subprocess.run([program], capture_output=True, check=True, timeout=20)
        if result.stdout or result.stderr:
            raise ValueError(result)
    reject(label, code, "result.1 ≡ n }", "result.1 ≡ n + 1 }",
           ("goal returns-clause-count", "result.1 ≡ n + 1"))
    # Mutate only a private copy. Give shared permissions in place of
    # the exclusive loan required by slice::from_raw_parts_mut.
    copy = folder / "rt_slice_ptr"
    shutil.copytree(library, copy)
    reject(f"//{folder.name}/{copy.name}", copy / "src/access.rt",
           "base.slice.borrowed_values_at T-name lifetime-a name p models",
           "base.slice.shared_values_at T-name lifetime-a p models",
           ("proofs/Access.antt:", "(only_starred", "tracks"))
    bazel(label)
    if (tree_hash(client) != stamp or tree_hash(copy) != tree_hash(library)
            or program.read_bytes() != verdict or program.with_suffix(".verdict").read_bytes() != verdict):
        raise ValueError("restoration changed slice contract evidence")
    package(helper, "rt_slice_ptr")
    print(json.dumps(dict(library=helper, caller=stamp, binary_and_verdict=sha256(verdict).hexdigest(),
                          rejected=["wrong length", "mutable access with shared permissions"])), flush=True)
