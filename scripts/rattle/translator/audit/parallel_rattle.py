"""Runtime-only clients of the private write experiment.

Invoked by reach::client::parallel::run_clients. Nothing in the release
translator admits this slower foreign operation. Every executed Rattle
image must be UNPROVED and retain the real native instructions.
"""
import json
import os
from pathlib import Path
import re
import resource
import subprocess
import sys
import tempfile

from measure import digest
from native_release import exact_reference
import parallel_write as clients
import page_touches
import prefetch
import research
import verified
import volatile_object
import volatile_pool

WORKER = "bald_parallel_write"
SYMBOL = "bald_audit_prefetch"
ENTRY = bytes.fromhex("0f180fc3")
COMMON = ["bald_par", "rayon"]
IMPORTS = {
    "parallel_write": COMMON,
    "gdb_order": ["rustc_hash", *COMMON],
    "veneer_bins": ["bald_layout_merge_types", *COMMON],
    "pdb_first": COMMON,
    "hash_slots": [],
    "symbol_batches": ["bald_elf_abi", "bytemuck"],
    "strtab_chunks": ["bald_elf_abi", "bald_output_digest", "bytemuck", *COMMON],
    "reloc_order": ["bald_elf_types", *COMMON],
    "msf_ranges": COMMON,
    "merge_once": ["bald_input_storage", *COMMON],
}


def archive(stage):
    source = prefetch.sources()["inline"]
    body = source[source.index("{"):source.index("\n}") + 2]
    export = f'#![no_std]\n#[unsafe(no_mangle)]\npub extern "C" fn {SYMBOL}(address: *const i8) '
    obj = stage / "hint.o"
    subprocess.run(["rustc", "--edition=2024", "--crate-type=lib", "--crate-name=bald_hint", "-Dwarnings",
                    "-O", "-Cpanic=abort", "--emit=obj", "--target", verified.TARGET, "-", "-o", obj],
                   input=(export + body).encode(), check=True)
    if prefetch.instructions(obj, SYMBOL)[1] != ["prefetcht0 (%rdi)", "ret"]:
        raise ValueError("wrong hint instruction or operand")
    if subprocess.check_output(["nm", "-u", obj]):
        raise ValueError("unexpected hint dependencies")
    subprocess.run(["ar", "crs", stage / "libhint.a", obj], check=True)


def build(stage, name, src, deps):
    folder = stage / name
    (folder / "src").mkdir(parents=True)
    (folder / "src/main.rs").write_bytes(src)
    archive(folder)
    (folder / "BUILD.bazel").write_text(
        'load("//bazel:rules.bzl", "rattle_binary")\n'
        'load("@rules_cc//cc:cc_import.bzl", "cc_import")\n'
        'cc_import(name="hint", static_library="libhint.a")\n'
        f'rattle_binary(name="{name}", crate_edition="2024", const_eval=True, debug_assertions=False, '
        f'o3=True, proved=False, fallback=False, cc_deps=[":hint"], deps={json.dumps(["//library/std", *deps])})\n')
    stamp = verified.tree_hash(folder)
    result = research.bazel(f"//{stage.name}/{name}", check=False)
    if result.returncode:
        raise RuntimeError(result.stderr[-4500:])
    image = verified.WORKSPACE / "bazel-bin" / stage.name / name / name
    if (verified.tree_hash(folder) != stamp or digest(image) != digest(image.with_suffix(".unproved"))
            or image.with_suffix(".verdict").exists()):
        raise ValueError("changed inputs or unexpected verdict")
    print(name, "UNPROVED", stamp, digest(image), flush=True)
    return image


def check_store(label, probe, version):
    directory = verified.package(label, WORKER)
    if probe["status"] != {"stage": "passed MIR"}:
        raise ValueError("missing byte store check")
    helper = verified.package(probe["label"], "rt_byte_store")
    native = json.loads((helper / "native.json").read_bytes())
    expected = page_touches.check_native(native, probe["label"], helper, version)
    if json.loads((directory / "byte-store-dependency.json").read_bytes()) != expected:
        raise ValueError("different byte store dependency")

    def body(text):
        start = text.index("pub fn prefault_uninit<")
        return text[start:text.index("\n}", start) + 2]

    original = body(prefetch.SOURCE.read_text())
    generated = body((directory / "src/lib.rs").read_text())
    if (original.count("std::ptr::write_volatile") != 1
            or generated != original.replace("std::ptr::write_volatile", "::rt_byte_store::write_volatile")):
        raise ValueError("prefault loop or operand changed")
    return expected


def inspect(image, name):
    sections, symbols = (subprocess.check_output(["objdump", flag, image], text=True) for flag in ("-h", "-t"))
    if name in ("parallel_write", "nested_writes"):
        volatile_pool.check_linked(image.read_bytes(), sections, symbols)
        volatile_object.check_bindings(image.read_bytes(), sections, symbols, "rt_byte_store",
                                       {page_touches.SYMBOL: page_touches.STORE}, adapters=True)
    if name == "nested_writes":
        if SYMBOL in symbols:
            raise ValueError("unexpected outlined hint in the automatic worker")
        return
    if name == "parallel_write" or clients.CASES[name][2]:
        volatile_object.check_bindings(image.read_bytes(), sections, symbols, WORKER, {SYMBOL: ENTRY}, adapters=True)
        asm = subprocess.check_output(["objdump", "-d", "--no-show-raw-insn", image], text=True)
        calls = re.findall(rf"^\s*[0-9a-f]+:\s+(?:call|jmp)\s+\w+ <{WORKER}::{SYMBOL}::adapter>$", asm, re.M)
        if not calls:
            raise ValueError("no call to the outlined prefetch")
        print(name, len(calls), "static calls to the foreign prefetch adapter", flush=True)


def check_layouts(folder, name, expected, layouts):
    # Check every target unit, including the driver. A downstream library
    # can instantiate a different owner without the driver ever naming it.
    units = {*expected, name}
    if (not (folder / "observe-cells").is_file() or name in expected
            or any({p.stem for p in folder.glob("*." + ext)} != units for ext in ("reach", "cells"))):
        raise ValueError("incomplete client layout capture")
    required = units & {"parallel_write", "nested_writes", "merge_once", "bald_layout_merge_types"}
    for unit in sorted(units):
        with (folder / (unit + ".reach")).open("rb") as trace:
            if not trace.readline().startswith(f"U\t{unit}\t".encode()):
                raise ValueError(f"wrong compiler unit for {unit}")
        for line in (folder / (unit + ".cells")).read_text().splitlines():
            owner, row = line.split("\t", 1)
            if owner not in expected or row not in layouts.get(owner, ()):
                raise ValueError(f"different union layout for {owner} in {unit}")
            if owner == WORKER:
                required.discard(unit)
    if required:
        raise ValueError(f"missing publication layout in {sorted(required)}")


def observed_reference(root, name, src, expected, observer, layouts):
    folder = root / "observation"
    folder.mkdir()
    (folder / "observe-cells").touch()
    env = dict(os.environ, REACH_DIR=str(folder), RUSTC_WRAPPER=str(observer), CARGO_INCREMENTAL="0")
    reference, _ = exact_reference(root, name, src, expected, build_env=env)
    check_layouts(folder, name, expected, layouts)
    if (root / "src/main.rs").read_bytes() != src:
        raise ValueError("changed reference client")
    return reference


def compare(name, package, expected, labels, observer, layouts):
    driver = clients.DRIVERS / (name + ".rs")
    src = driver.read_bytes()
    with (tempfile.TemporaryDirectory() as root,
          tempfile.TemporaryDirectory(dir=verified.WORKSPACE, prefix="write_trial_") as folder):
        reference = observed_reference(Path(root), name, src, expected, observer, layouts)
        if name == "parallel_write":
            clients.exercise(reference)
        else:
            clients.check_consumer(name, reference)
        image = build(Path(folder), name, src, [labels[key] for key in [package, *IMPORTS[name]]])
        before = digest(image)
        inspect(image, name)
        if name == "parallel_write":
            clients.exercise(image)
        else:
            for _ in range(2):
                output = subprocess.run([image], capture_output=True, timeout=120)
                if output.returncode or output.stdout != clients.CASES[name][0] or output.stderr:
                    raise RuntimeError(output)
        if before != digest(image) or src != driver.read_bytes():
            raise ValueError("image or client changed")


def published_layouts(report, labels):
    layouts = {k.replace("-", "_"): rows for k, rows in report["cell_layouts"].items()}
    for key in labels.keys() & layouts.keys():
        manifest_path = verified.package(labels[key], key) / "cell-union.json"
        if json.loads(manifest_path.read_bytes())["observations"] != layouts[key]:
            raise ValueError(f"changed publication layout for {key}")
    return layouts


def run(capture, out):
    def current(name):
        return json.loads((out / name).read_bytes())

    inventory = {"parallel_write": WORKER, **clients.PACKAGES}
    request = json.loads((capture / "invocation.json").read_bytes())["args"]
    if "bald-output-gdb-symbols" in request:
        inventory.update(clients.ADDITIONAL)
    roots = [key.replace("_", "-") for key in inventory.values()]
    manifest, read = verified.completed(capture, ["reach", "bald", *roots, "--release"])
    report = read("report.json")
    entries = read("plan.json")["packages"]
    probes = current("probes.json")
    labels = {k.replace("-", "_"): v for k, v in current("labels.json").items() if probes[k]["stage"] == "passed MIR"}
    if manifest["status"] != "failed" or report["validated"] is not True or report["target"] != verified.TARGET:
        raise ValueError("expected validated Rust evidence and a refused intrinsic")
    for key, label in labels.items():
        verified.package(label, key)
    layouts = published_layouts(report, labels)
    store = check_store(labels[WORKER], current("byte-store-probe.json"), manifest["tools"]["rustc"])
    _, helper, _ = volatile_pool.check_dependencies(
        lambda name: current(name) if name == "volatile-probe.json" else read(name), entries, manifest["tools"]["rustc"])
    # The queue retains its existing foreign calls. No trusted symbols
    # or unchecked proof assumptions are added to make this build.
    strict = research.bazel(helper, check=False)
    if not strict.returncode:
        raise ValueError("review new volatile proof before running")
    volatile_pool.check_proof(helper, strict.stderr)
    inputs = clients.selected_units(inventory)
    failures = []
    for name, package in inventory.items():
        if package not in labels:
            print(name, "blocked before execution", flush=True)
            if name in ("parallel_write", "hash_slots"):
                failures.append(name)
            continue
        for key, record in inputs[name].items():
            if any(value != report["expected_units"][key][field] for field, value in record.items()):
                raise ValueError(f"changed selected unit {key}")
        try:
            compare(name, package, inputs[name], labels, out / "observe", layouts)
        except (ValueError, RuntimeError, subprocess.SubprocessError) as error:
            print(name, "failed", error, file=sys.stderr, flush=True)
            failures.append(name)
    if check_store(labels[WORKER], current("byte-store-probe.json"), manifest["tools"]["rustc"]) != store:
        raise ValueError("byte store inputs changed")
    if inputs != clients.selected_units(inventory):
        raise ValueError("selected release inputs changed")
    for key, label in labels.items():
        verified.package(label, key)
    if failures:
        raise RuntimeError(f"failed client trials: {failures}")


if __name__ == "__main__":
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    run(Path(sys.argv[1]), Path(sys.argv[2]))
