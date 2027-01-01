"""Miri (memory-only client) and instrumented Rust (real pool client).

Resolve the same target libraries and selected features. Miri needs a
nightly and avoids queue operations and integer-address prefaulting.
The sanitizers use the repository compiler and its own runtime.
"""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from measure import digest
from native_release import _requirement
from verified import ROOT, TARGET, tree_hash

WORKER = "bald_parallel_write"
HELPERS = ["rt_initialized", "rt_vec_parts"]
NIGHTLY = "nightly-2026-08-15"


def manifest(name):
    return f'[package]\nname="{name}"\nversion="0.0.0"\nedition="2024"\n'


TOOLS = {"miri", "address", "thread"}


def instrumented(path, cargo, options, env, tool):
    from parallel_write import exercise
    # Compile every target edge with the same sanitizer. ThreadSanitizer
    # also requires a matching instrumented sysroot, including panic support.
    runtime = "asan" if tool == "address" else "tsan"
    flags = ["-Zbuild-std=std,panic_unwind"] if tool == "thread" else []
    env["RUSTFLAGS"] = f"-Zsanitizer={tool} -Cforce-frame-pointers=yes"
    env.pop("CARGO_ENCODED_RUSTFLAGS", None)
    env[runtime.upper() + "_OPTIONS"] = "halt_on_error=1" + (":detect_leaks=1" if tool == "address" else "")
    subprocess.run([*cargo, "build", *flags, "-j1", "--release", "--locked", "--target", TARGET, *options],
                   check=True, env=env)
    binary = path / "target" / TARGET / "release/write_memory"
    assembly = subprocess.check_output(["objdump", "-d", "--no-show-raw-insn", binary], text=True)
    if not any(f"<__{runtime}_{key}" in assembly for key in ("report_store", "write")):
        raise ValueError("missing sanitizer instrumentation")
    print(tool, digest(binary), flush=True)
    exercise(binary, controls=False, env=env)


def invoke(path, inputs, projected, helper_sources, tool):
    if tool not in TOOLS:
        raise ValueError("unknown memory check")
    miri = tool == "miri"
    cargo = ["cargo", "+" + NIGHTLY] if miri else ["cargo"]
    options = ["--offline", "--manifest-path", path / "Cargo.toml"]
    env = {**os.environ, "CARGO_TARGET_DIR": str(path / "target")}
    (path / "src").mkdir()
    fixture = ROOT / "fixtures/reach" / ("write_memory.rs" if miri else "parallel_write.rs")
    shutil.copyfile(fixture, path / "src/main.rs")
    shutil.copyfile(ROOT.parents[2] / "Cargo.lock", path / "Cargo.lock")
    deps = "[dependencies]\n"
    if not miri:
        env["RUSTC_BOOTSTRAP"] = "1"
        for name in ("bald_par", "rayon"):
            deps += _requirement(name, inputs[name])
    # Only the Miri driver calls the helper traits directly. In the
    # sanitizer build they are dependencies of the projected worker.
    helpers = HELPERS if miri or projected else ()
    for name in helpers:
        helper = path / name
        (helper / "src").mkdir(parents=True)
        (helper / "Cargo.toml").write_text(manifest(name))
        (helper / "src/lib.rs").write_bytes(helper_sources[name])
        if miri:
            deps += f'{name} = {{path="{name}"}}\n'
    selected = dict(inputs)
    if projected:
        folder = path / "projected"
        shutil.copytree(projected, folder / "src")
        # Keep the worker's workspace check-cfg settings in this private crate.
        worker_manifest = manifest("bald-parallel-write") + """[lints.rust]
unexpected_cfgs = { level = "warn", check-cfg = ['cfg(kani)', 'cfg(loom)'] }
[dependencies]
"""
        for name in HELPERS:
            worker_manifest += f'{name} = {{path="../{name}"}}\n'
        for name in ["bald_par", "rayon"]:
            worker_manifest += _requirement(name, inputs[name])
        (folder / "Cargo.toml").write_text(worker_manifest)
        selected.pop(WORKER)
        deps += 'bald-parallel-write = {path="projected"}\n'
    else:
        deps += _requirement(WORKER, inputs[WORKER])
    (path / "Cargo.toml").write_text('[workspace]\nresolver="3"\n' + manifest("write_memory") + deps)
    subprocess.run([*cargo, "metadata", "--format-version=1", "--filter-platform", TARGET, *options],
                   stdout=subprocess.DEVNULL, env=env, check=True)
    graph = json.loads(subprocess.check_output([*cargo, "build", "--release", "--locked", "--target", TARGET,
                       "-Z", "unstable-options", "--unit-graph", *options], env=env))
    targets = [u for u in graph["units"] if u["platform"] == TARGET and u["target"]["kind"] == ["lib"]]
    units = {u["target"]["name"]: u for u in targets}
    if len(units) != len(targets) or units.keys() != set(inputs) | set(helpers):
        raise ValueError("unexpected interpreter dependencies")
    for name in helpers:
        if Path(units[name]["target"]["src_path"]).read_bytes() != helper_sources[name]:
            raise ValueError(f"changed memory helper {name}")
    for name, spec in selected.items():
        unit = units[name]
        if (unit["pkg_id"] != spec["package_id"] or unit["features"] != spec["features"]
                or tree_hash(Path(unit["target"]["src_path"]).parent) != spec["original_sha256"]):
            raise ValueError(f"interpreter dependency drift in {name}")
    if projected and (units[WORKER]["features"] != inputs[WORKER]["features"]
                      or tree_hash(folder / "src") != tree_hash(projected)):
        raise ValueError("changed projected library")
    if not miri:
        instrumented(path, cargo, options, env, tool)
        if digest(fixture) != digest(path / "src/main.rs"):
            raise ValueError("changed sanitizer driver")
        return
    command = [*cargo, "miri", "run", "--release", "--locked", "-j1", *options]
    mode = "projected" if projected else "original"
    for model in ["", " -Zmiri-tree-borrows"]:
        env["MIRIFLAGS"] = "-Zmiri-strict-provenance -Zmiri-seed=17" + model
        for case in ([], ["--", "unwritten"], ["--", "overlap"], ["--", "whole"]):
            run = subprocess.run([*command, *case], env=env, text=True, capture_output=True, timeout=1200)
            if not case:
                if run.returncode or "error:" in run.stderr or run.stdout != "memory checks passed\n":
                    raise RuntimeError(run.stderr[-4500:] + run.stdout)
            elif case[-1] == "overlap":
                if (not run.returncode or "Undefined Behavior" not in run.stderr or "data race" not in run.stderr.lower()
                        or "write_memory" not in run.stderr or "SharedMut" not in run.stderr or run.stdout):
                    raise RuntimeError("unexpected race control\n" + run.stderr[-3500:])
            elif case[-1] == "whole":
                rules = "Tree Borrows" if model else "Stacked Borrows"
                if (not run.returncode or run.stdout or "Undefined Behavior" not in run.stderr
                        or "writer_borrows::first" not in run.stderr or "protected" not in run.stderr
                        or rules not in run.stderr):
                    raise RuntimeError("unexpected whole-slice control\n" + run.stderr[-3500:])
            elif (not run.returncode or "Undefined Behavior" not in run.stderr or "uninitialized" not in run.stderr
                  or "assume_init_prefix(&room, 3)" not in run.stderr or run.stdout):
                raise RuntimeError("unexpected negative control\n" + run.stderr[-3500:])
        print(mode, env["MIRIFLAGS"], "passed and detected a race, an unwritten slot and aliasing", flush=True)
    if digest(fixture) != digest(path / "src/main.rs"):
        raise ValueError("changed Miri driver")


def check(projected=None, helper_sources=None, tool="miri"):
    from parallel_write import selected_units
    wanted = {"memory": WORKER}
    inputs = selected_units(wanted)["memory"]
    if not helper_sources:
        helper_sources = {key: (ROOT / "src/initialized" / file).read_bytes()
                          for key, file in zip(HELPERS, ["slice.rs", "parts.rs"])}
    with tempfile.TemporaryDirectory() as tmp:
        invoke(Path(tmp), inputs, projected, helper_sources, tool)
    if inputs != selected_units(wanted)["memory"]:
        raise ValueError("release graph changed during the run")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--tool", choices=sorted(TOOLS), default="miri")
    check(tool=parser.parse_args().tool)
