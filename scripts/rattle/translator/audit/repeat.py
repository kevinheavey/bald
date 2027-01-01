"""Check two clean generations with one pinned translator and toolchain.

Passing this audit establishes reproducible observations. Check the recorded
probe outcome separately, as a blocked translation can also be reproducible.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from measure import digest
from verified import ROOT, TARGET, tree_hash

HELPERS = {
    "vector-probe.json": "rt_simd",
    "dispatch-probe.json": "rt_dispatch",
    "buffer-probe.json": "rt_buf",
    "slice-pointer-probe.json": "rt_slice_ptr",
    "system-probe.json": "rt_system",
    "join-probe.json": "rt_join",
    "cpu-probe.json": "rt_cpu",
    "linux-probe.json": "rt_linux",
    "volatile-probe.json": "rt_volatile",
    "process-probe.json": "rt_process",
    "command-probe.json": "rt_command",
    "process-inputs-probe.json": "rt_inputs",
    "initialized-probe.json": "rt_initialized",
    "prefix-probe.json": "rt_prefix",
    "byte-store-probe.json": "rt_byte_store",
    "byte-operations-probe.json": "rt_byte_operations",
    "rename-probe.json": "rt_rename",
    "errno-probe.json": "rt_errno",
}


def fingerprint(value):
    data = json.dumps(value, sort_keys=True, separators=(",", ":"))
    return sha256(data.encode()).hexdigest()


def save(path, value):
    path.write_text(json.dumps(value, sort_keys=True, indent=2) + "\n")


def pinned_tool(dest):
    result = subprocess.run(["cargo", "build", "--offline", "--locked", "--message-format=json-render-diagnostics"],
                            cwd=ROOT, check=True, stdout=subprocess.PIPE, text=True)
    rows = [json.loads(line) for line in result.stdout.splitlines()]
    exe, = [Path(r["executable"]) for r in rows if r.get("executable") and r["target"]["name"] == "bald-rattle"]
    shutil.copy2(exe, dest)
    if digest(exe) != digest(dest):
        raise RuntimeError("translator changed during copy")


def toolchain(base):
    paths = [base / "build/rattle", base / "bazel/rules.bzl"]
    for name in ("core", "os", "access", "heap", "global", "alloc", "std"):
        for suffix in ("rti", "rtc"):
            paths.append(base / f"bazel-bin/library/{name}/{name}.{suffix}")
    return {str(p.relative_to(base)): digest(p) for p in paths}


def stage_inputs(repo, tmp):
    stage = tmp / "stage"
    stage.mkdir()
    for part in ("bazel", "build", "library", "bazel-bin"):
        (stage / part).symlink_to((repo / part).resolve(strict=True), target_is_directory=True)
    return stage


def normalize(value, tmp):
    # Only ephemeral directory names vary. Preserve every error message,
    # source coordinate, library name, feature, host digest and label.
    if isinstance(value, str):
        value = value.replace(str(tmp) + "/", "<trial>/")
        if value == str(tmp):
            return "<trial>"
        return re.sub(r"(<trial>/(?:stage/)?)\.tmp[a-zA-Z0-9]{6}(?=/)", r"\1.tmp<random>", value)
    if isinstance(value, list):
        return [normalize(item, tmp) for item in value]
    if isinstance(value, dict):
        mapped = {normalize(k, tmp): normalize(v, tmp) for k, v in value.items()}
        if len(mapped) != len(value):
            raise ValueError("diagnostic keys collide during normalization")
        return mapped
    return value


def scripts(records, tmp):
    # The manifest identifies the original bytes. Read those exact bytes
    # back from the trial's private target before replacing absolute paths.
    if not records:
        return []
    matches = {}
    for log in (tmp / "cargo").rglob("run/stdout"):
        if not log.is_file() or log.is_symlink() or not log.resolve().is_relative_to(tmp / "cargo"):
            raise ValueError(f"unexpected Cargo log {log}")
        content = log.read_bytes()
        canonical = content.replace(os.fsencode(tmp) + b"/", b"<trial>/")
        matches[sha256(content).hexdigest()] = sha256(canonical).hexdigest()
    result = []
    for item in records:
        raw = item["stdout_sha256"]
        if raw not in matches:
            raise ValueError(f"missing or changed output for {item['package_id']}")
        result.append(dict(item, stdout_sha256=matches[raw]))
    return sorted(result, key=lambda r: json.dumps(r, sort_keys=True))


def verified_support(result):
    """Require a successful helper report for every declared support package."""
    support = result["plan.json"]["source_forms"]["support"]
    labels = {}
    for filename, name in HELPERS.items():
        if filename not in result:
            continue
        helper = result[filename]
        label = helper["label"]
        if (label not in support or label.rsplit("/", 1)[-1] != name
                or helper["status"] != {"stage": "passed MIR"} or name in labels):
            raise ValueError("unexpected helper graph")
        labels[name] = label
    if set(labels.values()) != set(support):
        raise ValueError("incomplete helper graph")
    return labels


def verify_roots(requested, plan, graph):
    """Cargo accepts a package selector. The planner records the library key."""
    selected = set()
    for i in graph["roots"]:
        unit = graph["units"][i]
        if unit["mode"] != "build" or unit["platform"] != TARGET:
            raise ValueError("unexpected Cargo root target")
        selected.add((unit["pkg_id"], unit["target"]["name"].replace("-", "_")))
    if len(plan["roots"]) != len(requested):
        raise ValueError("different number of selected roots")
    matched = set()
    for request, key in zip(requested, plan["roots"]):
        package = plan["packages"][key]["package_id"]
        identity = package, key.replace("-", "_")
        if identity not in selected:
            raise ValueError("planned package is not a Cargo root")
        matched.add(identity)
        name, sep, version = request.partition("@")
        origin, _, release = package.rpartition("#")
        if "@" in release:
            declared, pinned = release.rsplit("@", 1)
        elif origin.startswith("path+file:"):
            declared, pinned = key, release
        else:
            raise ValueError("missing package identity")
        if (not pinned or not name or (sep and version != pinned)
                or (name != declared and (sep or name != key))):
            raise ValueError(f"selected package {package} does not match {request}")
    if matched != selected:
        raise ValueError("extra Cargo roots")


def read_run(path, args, exe, stage, status):
    invocation = json.loads((path / "invocation.json").read_bytes())
    files = {"cargo-units.json", "cargo-build.json", "plan.json", "coverage.json", "probes.json", "summary.json"}
    files.update(name for name in HELPERS if (path / name).exists())
    tools = invocation["tools"]
    if (set(invocation["sha256"]) != files or invocation["args"] != args or path.name != invocation["id"]
            or status not in (0, 1) or invocation["status"] != ("failed" if status else "succeeded")
            or tools["rattle"] != str(stage) or tools["translator_sha256"] != digest(exe)
            or tools["rattle_sha256"] != digest(stage / "build/rattle")):
        raise RuntimeError(f"invalid or incomplete probe {path}")
    result = {"tools": tools, "status": invocation["status"], "args": invocation["args"]}
    for name, expected in invocation["sha256"].items():
        data = (path / name).read_bytes()
        if sha256(data).hexdigest() != expected:
            raise RuntimeError(f"altered probe data {name}")
        result[name] = json.loads(data)
    plan = result["plan.json"]
    coverage = result["coverage.json"]
    verify_roots(args[1:-1], plan, result["cargo-units.json"])
    if (plan["target"] != TARGET or plan["action"] != "probe"
            or result["cargo-build.json"].get("successful", True) is not True
            or coverage["selected"] != len(plan["packages"]) or coverage["generated"] != len(result["probes.json"])
            or bool(coverage["blockers"]) != bool(status)):
        raise ValueError("inconsistent Cargo check or probe outcome")
    inventory = {}
    for key, package in plan["packages"].items():
        if package["eligible"] != (package["label"] is not None):
            raise ValueError(f"inconsistent eligibility {key}")
        if package["eligible"]:
            inventory[key.replace("-", "_")] = package["label"]
    if len(inventory) != plan["eligible_count"] or len(inventory) != coverage["generated"]:
        raise ValueError("unexpected generated graph")
    for name, label in verified_support(result).items():
        if name in inventory:
            raise ValueError("helper conflicts with generated library")
        inventory[name] = label
    for name, label in inventory.items():
        match = re.fullmatch(r"//bald_translated/([a-f0-9]{64})/" + re.escape(name), label)
        if not match or tree_hash(stage / label[2:]) != match[1]:
            raise ValueError(f"changed generated package {name}")
    result["published"] = inventory
    published = stage / "bald_translated"
    result["output_digest"] = tree_hash(published) if inventory or published.exists() else None
    return result


def inputs(graph):
    files = {ROOT.parents[2] / name for name in ("Cargo.toml", "Cargo.lock", "rust-toolchain.toml")}
    dirs = set()
    for unit in graph["units"]:
        entry = Path(unit["target"]["src_path"])
        if entry.name in ("lib.rs", "main.rs") and entry.parent.name == "src":
            dirs.add(entry.parent)
            files.add(entry.parents[1] / "Cargo.toml")
        else:
            files.add(entry)
    return {str(f): digest(f) for f in files} | {str(d): tree_hash(d) for d in dirs}


def compare(left, right):
    if type(left) is not type(right):
        return ["<value>"]
    if isinstance(left, list):
        differences = [f"{i}/{item}" for i, (a, b) in enumerate(zip(left, right)) for item in compare(a, b)]
        if len(left) != len(right):
            differences.append("<length>")
        return differences
    if not isinstance(left, dict):
        return [] if left == right else ["<value>"]
    differences = []
    for key in sorted(left.keys() | right.keys()):
        if key not in left or key not in right:
            differences.append(key)
        else:
            differences.extend(f"{key}/{item}" for item in compare(left[key], right[key]))
    return differences


def trial(exe, repo, args):
    with tempfile.TemporaryDirectory(prefix="translation_") as temp:
        tmp = Path(temp).resolve()
        stage = stage_inputs(repo, tmp)
        env = dict(os.environ, CARGO_INCREMENTAL="0", CARGO_NET_OFFLINE="true", CARGO_TARGET_DIR=str(tmp / "cargo"),
                   RATTLE_ROOT=str(stage), TMPDIR=str(tmp))
        result = subprocess.run([exe, *args], cwd=ROOT, text=True, capture_output=True, env=env)
        match = re.search(r"^Reports: (.+)$", result.stdout, re.M)
        if not match:
            raise RuntimeError(result.stderr)
        path = Path(match[1])
        print(path, "exit", result.returncode, flush=True)
        try:
            data = read_run(path, args, exe, stage, result.returncode)
        except Exception:
            print(result.stderr[-4096:], flush=True)
            raise
        data["sources"] = inputs(data["cargo-units.json"])
        build = data["cargo-build.json"]
        build["scripts"] = scripts(build["scripts"], tmp)
        return path, tmp, normalize(data, tmp)


def run(output, packages):
    output.mkdir(mode=0o700)
    repo = Path(os.environ.get("RATTLE_TOOLCHAIN", "/workspace/rattle/rattle")).resolve(strict=True)
    args = ["probe", *packages, "--release"]
    baseline = toolchain(repo)
    summary = {"args": args, "toolchain": baseline, "runs": [], "matched": False}
    with tempfile.TemporaryDirectory() as folder:
        exe = Path(folder) / "bald-rattle"
        pinned_tool(exe)
        trials = []
        for index in (1, 2):
            print("clean generation", index, args, flush=True)
            path, scratch, data = trial(exe, repo, args)
            if toolchain(repo) != baseline or inputs(data["cargo-units.json"]) != data["sources"]:
                raise RuntimeError("source or toolchain changed")
            trials.append(data)
            summary["runs"].append({"path": str(path), "temporary": str(scratch), "probe": data["status"],
                                    "digests": {k: fingerprint(v) for k, v in data.items()}})
            save(output / "repeat.json", summary)
            print(data["coverage.json"]["totals"], flush=True)
        summary["differences"] = compare(*trials)
        a, b = summary["runs"]
        summary["matched"] = not summary["differences"] and a["digests"] == b["digests"]
        save(output / "repeat.json", summary)
        if not summary["matched"]:
            raise RuntimeError(summary["differences"][:20])
    print("identical clean generations", len(trials[0]["published"]), trials[0]["status"], flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("packages", nargs="*", default=["bald"])
    options = parser.parse_args()
    run(options.output.resolve(), options.packages)
