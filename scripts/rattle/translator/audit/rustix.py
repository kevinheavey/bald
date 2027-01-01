"""Compare the public Rust and Rust-dialect rustix APIs, including error paths."""
from hashlib import sha256
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile

import linux_calls
import native_release
import research
from verified import TARGET, WORKSPACE, command_sources, package, release_probe, tree_hash

FEATURES = {
    "bitflags": ["std"],
    "linux_raw_sys": ["auxvec", "default", "elf", "errno", "general", "ioctl", "no_std", "prctl", "std"],
    "rustix": ["alloc", "default", "fs", "process", "std", "stdio", "thread"],
}
NUMERIC = b"1e0 1.000E0\n1e1 1.000E1\n3.7e1 3.700E1\n1.23456789e8 1.235E8\n2.147483647e9 2.147E9\n"
PANIC = b"cstr argument contains embedded NUL bytes"


def process(read, entry):
    edit, = [e for e in entry["transformations"] if e.get("rule") == "borrowed child process ID"]
    label = edit["library"]
    # Older captures kept borrowed IDs in a separate crate. Only a single
    # implementation may supply the child type in a given comparison.
    kind = "command" if label.endswith("/rt_command") else "process"
    helper = package(label, f"rt_{kind}")
    directory = package(entry["label"], "rustix")
    site, = edit["sites"]
    if (not edit["fixed_width"] or edit["classification"] != "foreign" or site["path"] != "pid.rs"
            or site["calls"] != 1 or site["replacement"] != f"::rt_{kind}::Child"
            or read(f"{kind}-probe.json") != {"label": label, "status": {"stage": "passed MIR"}}
            or edit != json.loads((directory / f"{kind}-dependency.json").read_bytes())
            or sha256((helper / "src/lib.rt").read_bytes()).hexdigest() != edit["source_sha256"]):
        raise ValueError("child process handle changed")
    if kind == "command":
        command_sources(helper, edit)
        param, = edit["parameters"]
        if (param["unit"] != "rustix" or not param["function"].endswith("::from_child")
                or param["handle"] != "child" or param["index"] != 0 or "result" in param):
            raise ValueError("unexpected child process parameter")
    return label


def check_edits(entry):
    edits = [e for e in entry["transformations"] if e.get("rule")]
    pointers, = [e for e in edits if e["rule"] == "C void pointer conversions"]
    storage, = [e for e in edits if e["rule"] == "opaque function storage"]
    standard, = [e for e in edits if e["rule"] == "standard method spellings"]
    methods = standard["sites"]
    macro, = [site for site in methods if site["source"] == "::core::primitive::str::bytes"]
    if (len(pointers["sites"]) != 9 or storage["conversions"] != 1 or len(methods) != 7
            or not standard["exported_forwarder"] or (macro["library_uses"], macro["test_uses"]) != (3, 18)
            or sorted(s["source"] for s in methods if s["file"] == "pid.rs") != ["self.0"] * 2
            or sum(s["file"] == "path/arg.rs" for s in methods) != 4):
        raise ValueError("review changed coverage")


def inputs(run):
    manifest, read = release_probe(run, linux_calls.REQUEST)
    plan, probes = read("plan.json"), read("probes.json")
    entries = plan["packages"]
    if (manifest["status"] != "succeeded" or set(entries) != set(FEATURES)
            or probes != {name: {"stage": "passed MIR"} for name in FEATURES}
            or plan["source_forms"]["root_counts"] != {"rust_rs": 3}
            or plan["source_forms"]["support_root_counts"] != {"native_rt": 1, "rust_rs": 1}):
        raise ValueError("expected the three release packages and their two helpers")
    cargo = read("cargo-units.json")
    units = cargo["units"]
    root, = cargo["roots"]
    if units[root]["target"]["name"] != "rustix":
        raise ValueError("expected rustix as the Cargo root")
    labels = {}
    expected = {}
    for name, features in FEATURES.items():
        entry = entries[name]
        unit, = [u for u in units if u["target"]["name"] == name and u["platform"] == TARGET]
        deps = sorted(e["extern_crate_name"] for e in unit["dependencies"]
                      if units[e["index"]]["target"]["kind"] == ["lib"])
        if (unit["mode"] != "build" or unit["target"]["kind"] != ["lib"] or unit["profile"]["name"] != "release"
                or not entry["eligible"] or unit["profile"] != entry["cargo_profile"]
                or unit["pkg_id"] != entry["package_id"] or entry["features"] != features or unit["features"] != features
                or entry["dependencies"] != deps or deps != (["bitflags", "linux_raw_sys"] if name == "rustix" else [])):
            raise ValueError(f"changed Cargo unit for {name}")
        package(entry["label"], name)
        labels[name] = entry["label"]
        original = Path(unit["target"]["src_path"]).parent
        expected[name] = dict(features=features, package_id=unit["pkg_id"], original_sha256=tree_hash(original))
    check_edits(entries["rustix"])
    label = process(read, entries["rustix"])
    labels[Path(label).name] = label
    _, _, labels["rt_linux"], archive, *_ = linux_calls.inputs(run)
    build = (package(labels["rustix"], "rustix") / "BUILD.bazel").read_text()
    if any(label not in build for name, label in labels.items() if name != "rustix"):
        raise ValueError("changed rustix dependency")
    return labels, expected, archive, Path(__file__).with_suffix(".rs.in").read_bytes()


def check_result(result, cpu, *, invalid, translated):
    if invalid:
        expected = -signal.SIGILL if translated else 101
        if result.returncode != expected or result.stdout or result.stderr.splitlines().count(PANIC) != 1:
            raise RuntimeError(f"embedded NUL was not rejected as expected: {result!r}")
    elif result.returncode or result.stderr or result.stdout != NUMERIC + f"cpu {cpu}\n".encode():
        raise RuntimeError(f"public API mismatch: {result!r}")


def exercise(path, directory, processors, *, translated):
    data = directory / "input"
    for cpu in processors:
        for invalid in [False, True]:
            data.write_bytes(linux_calls.FILE)
            command = ["taskset", "-c", str(cpu), path] + (["bad"] if invalid else [])
            result = subprocess.run(command, cwd=directory, stdin=subprocess.DEVNULL, capture_output=True, timeout=30)
            check_result(result, cpu, invalid=invalid, translated=translated)
            if data.read_bytes() != linux_calls.FILE:
                raise RuntimeError("file modified by read-only client")


def process_products(root):
    # The helper defines no tests. Bazel emits an empty tests.theorem for it.
    # The library's theorem and typing files contain the actual check results.
    for suffix in [".theorem", ".tests.theorem", ".typing"]:
        product = root.with_suffix(suffix)
        if not product.is_file() or (suffix != ".tests.theorem" and not product.stat().st_size):
            raise ValueError(f"missing process check {suffix}")


def dependency(labels):
    # The standard Child method remains a Rust import even when the
    # library's theorem and typing checks succeed.
    name, = labels.keys() & {"rt_command", "rt_process"}
    research.bazel(labels[name])
    root = WORKSPACE / "bazel-bin" / labels[name].removeprefix("//") / name
    process_products(root)
    required = labels["linux_raw_sys"]
    result = research.bazel(required, check=False)
    if result.returncode == 0:
        raise RuntimeError("review newly checked dependency before attempting the next proof")
    actions = research.failures(result.stderr)
    if (set(actions) != {required + ":linux_raw_sys" + suffix for suffix in ["", ".tests"]}
            or any(a["errors"] != 135 or a["unresolved_names"] for a in actions.values())):
        raise RuntimeError("unexpected proof blocker")
    return required, result.stderr


def compare(run):
    snapshot = inputs(run)
    labels, expected, archive, source = snapshot
    allowed = os.sched_getaffinity(0)
    processors = [min(allowed), max(allowed)]
    with tempfile.TemporaryDirectory() as folder, tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="process_") as stage:
        work = Path(folder)
        original = work / "original"
        rustc = native_release.compiler([linux_calls.REQUEST], ["rustix"], expected=expected)
        subprocess.run([*rustc, "-", "-o", original], input=source, check=True)
        exercise(original, work, processors, translated=False)
        required, diagnostics = dependency(labels)
        trial = research.trial(Path(stage), "api", source, [labels["rustix"]], diagnostics,
                               tree_hash(package(required, "linux_raw_sys")), checked=required, foreign=True)
        exercise(trial, work, processors, translated=True)
    if inputs(run) != snapshot:
        raise RuntimeError("release or caller inputs changed")
    print(json.dumps(dict(run=run.name, rustix=labels["rustix"], archive=archive, processors=processors,
                          client_sha256=sha256(source).hexdigest(), arguments_matched=True,
                          embedded_nul=dict(rust=101, rattle="SIGILL", same_message=True),
                          blocked_by=required, client_verdict_attempted=False, execution="UNPROVED")))


if __name__ == "__main__":
    compare(Path(sys.argv[1]).resolve(strict=True))
