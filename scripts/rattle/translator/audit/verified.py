"""Match local audit inputs to a completed translator run and its source tree."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
WORKSPACE = Path(os.getenv("RATTLE_ROOT", ROOT / "target/isolated/rattle"))
TARGET = "x86_64-unknown-linux-gnu"


def tree_hash(path):
    # Same recursive encoding as src/emit.rs. Include BUILD files and reject
    # symlinks as the publisher does.
    digest = sha256()
    for entry in sorted(path.iterdir(), key=lambda p: os.fsencode(p.name)):
        digest.update(os.fsencode(entry.name))
        if entry.is_symlink() or not (entry.is_file() or entry.is_dir()):
            raise RuntimeError(f"unexpected package entry {entry}")
        if entry.is_dir():
            digest.update(bytes((0, 1)))
            digest.update(tree_hash(entry).encode())
        else:
            digest.update(bytes((0, 2)))
            digest.update(sha256(entry.read_bytes()).digest())
    return digest.hexdigest()


def package(label, name):
    match = re.fullmatch(r"//bald_translated/([0-9a-f]{64})/" + re.escape(name), label)
    if not match:
        raise RuntimeError(f"invalid label for {name}")
    path = WORKSPACE / label.removeprefix("//")
    if path.is_symlink() or tree_hash(path) != match[1]:
        raise RuntimeError(f"generated package changed {label}")
    return path


def command_sources(folder, edit):
    """Bind a captured command library, its host adapter and proofs to this checkout."""
    for generated, source, field in (
        ("src/lib.rt", "lib.rt", "source_sha256"),
        ("host.rs", "host.rs", "host_sha256"),
        ("proofs/Lib.antt", "proofs/Lib.antt", "proofs_sha256"),
    ):
        data = (folder / generated).read_bytes()
        if (sha256(data).hexdigest() != edit.get(field)
                or data != (ROOT / "src/command" / source).read_bytes()):
            raise ValueError(f"changed command implementation: {generated}")


def completed(path, args):
    """Read hash-bound files of one completed invocation, including failed surveys."""
    manifest = json.loads((path / "invocation.json").read_bytes())
    if (manifest["id"] != path.name or manifest["status"] not in ("failed", "succeeded")
            or manifest["args"] != args):
        raise ValueError(f"expected completed {args} invocation")

    def read(file):
        if Path(file).name != file:
            raise ValueError("expected a report name")
        data = (path / file).read_bytes()
        if sha256(data).hexdigest() != manifest["sha256"][file]:
            raise ValueError(f"changed {file}")
        return json.loads(data)

    return manifest, read


def release_probe(path, request, *, flags=()):
    """Read one completed release probe, even when only part reached MIR."""
    return completed(path, ["probe", request, "--release", *flags])


def single_release(path, request, name, features=()):
    """One successful Cargo library probe, with its exact features and hashes."""
    manifest, read = release_probe(path, request)
    if manifest["status"] != "succeeded":
        raise ValueError(f"expected successful {request} release probe")
    unit, = read("cargo-units.json")["units"]
    entry = read("plan.json")["packages"][name]
    if (read("probes.json") != {name: {"stage": "passed MIR"}}
            or unit["target"]["name"] != name or unit["platform"] != TARGET
            or unit["profile"]["name"] != "release" or sorted(unit["features"]) != sorted(features)
            or sorted(entry["features"]) != sorted(features)
            or unit["pkg_id"] != entry["package_id"] or not unit["pkg_id"].endswith("#" + request)):
        raise ValueError("wrong library or feature set")
    original = Path(unit["target"]["src_path"]).parent
    expected = dict(features=list(features), package_id=unit["pkg_id"], original_sha256=tree_hash(original))
    return entry, original, expected, read


def report(path, command):
    run = path.resolve(strict=True)
    manifest = json.loads((run / "invocation.json").read_bytes())
    required = {"report.json", "comparison.json"} if command == "focus" else {
        "report.json", "probes.json", "summary.json"
    }
    if manifest["id"] != run.name or manifest["args"][0] != command or manifest["status"] != "succeeded":
        raise RuntimeError(f"expected a completed, successful {command} run at {path}")
    if not required.issubset(manifest["sha256"]):
        raise RuntimeError(f"incomplete manifest in {run}")
    for name, digest in manifest["sha256"].items():
        if Path(name).name != name or sha256((run / name).read_bytes()).hexdigest() != digest:
            raise RuntimeError(f"report changed {name}")
    result = json.loads((run / "report.json").read_bytes())
    if not result["validated"] or result["target"] != TARGET:
        raise RuntimeError(f"incomplete validation in {run}")
    if command == "reach":
        checks = json.loads((run / "probes.json").read_bytes())
        if result["application"] != "bald" or any(
                checks[name]["stage"] != "passed MIR" for name in result["labels"]):
            raise RuntimeError(f"missing Bald MIR comparison in {run}")
        names = {name.replace("-", "_") for name in result["labels"]}
        if len(names) != len(result["labels"]):
            raise RuntimeError("ambiguous Cargo library names")
        for name in result["labels"]:
            unit = result["expected_units"][name.replace("-", "_")]
            source = Path(unit["source"])
            digest = unit.get("original_sha256")
            # Only watched dependencies have reduction records. Workspace
            # clients still need a source hash and a complete Cargo unit.
            record = result["libraries"].get(name)
            if (not digest or record is not None and digest != record.get("original_sha256")
                    or source.name != "lib.rs" or source.is_symlink() or source.parent.is_symlink()
                    or tree_hash(source.parent) != digest):
                raise RuntimeError(f"missing or changed application input for {name}")
    else:
        if not json.loads((run / "comparison.json").read_bytes())["matched"]:
            raise RuntimeError(f"failed differential comparison in {run}")
        for name, client in result["comparison"]["clients"].items():
            source = Path(client["source"])
            if source.is_symlink() or sha256(source.read_bytes()).hexdigest() != client["sha256"]:
                raise RuntimeError(f"changed client source for {name}")
    return result


def generation(run, roots):
    run = run.resolve(strict=True)
    invocation = json.loads((run / "invocation.json").read_bytes())
    plan = (run / "plan.json").read_bytes()
    if (invocation["id"] != run.name or invocation["args"] != ["generate", *roots, "--release"]
            or invocation["status"] != "succeeded"
            or sha256(plan).hexdigest() != invocation["sha256"]["plan.json"]):
        raise RuntimeError(f"invalid generation at {run}")
    data = json.loads(plan)
    if data["action"] != "generate" or data["target"] != TARGET or data["roots"] != roots:
        raise RuntimeError(f"mismatched generation {run}")
    for name, unit in data["packages"].items():
        if not unit["eligible"] or unit["cargo_profile"]["name"] != "release":
            raise RuntimeError(f"missing release package {name}")
        package(unit["label"], name.replace("-", "_"))
    return data["packages"]
