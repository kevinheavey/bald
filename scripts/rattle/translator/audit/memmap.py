"""Check the whole automatically generated memmap2 release library on GNU/Linux."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

import gnu_boundary
import memmap_abi
import memmap_trace
from measure import digest, measure
from native_release import compiler
from research import bazel, failures, trial
from verified import ROOT, WORKSPACE, TARGET, package, release_probe, tree_hash

REQUEST = "memmap2"
PROGRAM = "remapping"
CLIENT = Path(__file__).with_suffix(".rs")


def check_edits(original, folder):
    files = {file.name: file.read_bytes() for file in original.iterdir()}
    if (digest(original / "lib.rs") != "b2476763020a406f807dff34e73ea5450ae94df8b4af41a4d9a117649a33d616"
            or digest(original / "unix.rs") != "bd3f856017223c3fe8f7b06909504780fc54c7bb500306ad56dabe722392c562"):
        raise ValueError("review changed mapping source")
    edits = [
        ("unix.rs", b'target_env = "musl"', b"any()", 2),
        ("unix.rs", b"io::Error::last_os_error()", b"::rt_errno::Error::last_os_error()", 8),
        ("lib.rs", b"self.deref_mut()", b"self" + b" " * 12, 1),
    ]
    for name, before, after, count in edits:
        if files[name].count(before) != count:
            raise ValueError((name, before, count))
        files[name] = files[name].replace(before, after)
    if files != {file.name: file.read_bytes() for file in folder.iterdir()}:
        raise ValueError("additional edits to the mapping library")


def validated(run):
    expected, stub, caller, runtime, abi = gnu_boundary.validated(run, REQUEST, registry="0.9.11")
    _, read = release_probe(run, REQUEST)
    probe = read("errno-probe.json")
    helper = package(probe["label"], "rt_errno")
    unit, = [u for u in read("cargo-units.json")["units"] if u["target"]["name"] == REQUEST]
    check_edits(Path(unit["target"]["src_path"]).parent, caller / "src")
    edits = expected[REQUEST]["transformations"]
    if probe["status"] != {"stage": "passed MIR"}:
        raise ValueError("missing helper check")
    check_compiler(edits, stub, caller, runtime, abi, helper, probe["label"])
    return expected, stub, caller, runtime, abi, helper, probe["label"]


def check_compiler(edits, stub, caller, runtime, abi, helper, errno_label):
    selections, target, returned, error, tests = edits
    locked = tests["test_graph"]
    edge = locked["test_binding"]
    checks = abi["consumers"][REQUEST]["checks"]
    dep = json.loads((caller / "errno-dependency.json").read_bytes())
    old_path = "libc::unix::linux_like::linux::mremap"
    test_path = "libc::unix::linux_like::linux_l4re_shared::mremap"
    if (selections["file"] != "unix.rs" or target["value"] != "gnu" or target["checked"] != ["library", "test"]
            or returned["sites"][0]["rule"] != "deref_slice_return"
            or any(t["rust_mir_sha256"] != checks["mir_sha256"] for t in (returned, error))
            or locked["source_sha256"] != checks["original_sha256"] or locked["dev_names"] != ["owning_ref", "tempfile"]
            or edge["package_id"] != abi["package_id"] or not abi["package_id"].endswith("#libc@0.2.189")
            or not edge["test_package_id"].endswith("#libc@0.2.186")
            or edge["direct_call_moves"] != {old_path: test_path} or edge["mir_sha256"] != checks["mir_sha256"][1]
            or edge["features"] != ["default", "std"] or edge["selected_features"] != abi["features"]
            or abi["proof_sha256"] != digest(stub / "proofs/Lib.antt")):
        raise ValueError("unexpected ABI, lockfiles or Rust compiler checks")
    if (dep != error["support"] or dep["library"] != errno_label
            or error["classification"] != "foreign" or len(error["sites"]) != 8
            or dep["source_sha256"] != digest(helper / "src/lib.rs")
            or dep["source_sha256"] != digest(ROOT / "src/errno/lib.rs")
            or dep["target"] != TARGET or dep["runtime_sha256"] != digest(runtime)
            or dep["symbol"] != "__errno_location"
            or dep["export"] != {"weak": False, "version": "GLIBC_2.2.5", "ifunc": False}):
        raise ValueError("review errno staging")


def proof_diagnostics(expected, abi, errno_label):
    provider = expected["libc"]["label"]
    label = expected[REQUEST]["label"]
    proof = bazel(provider, check=False)
    products = WORKSPACE / "bazel-bin" / provider[2:]
    if proof.returncode or not all((products / ("libc." + ext)).is_file()
                                   for ext in ("theorem", "typing", "tests.theorem")):
        raise RuntimeError(proof.stderr)
    diagnostic = bazel(label, check=False)
    actions = failures(diagnostic.stderr)
    owner = label + ":" + REQUEST
    helper = errno_label + ":rt_errno"
    tests = owner + ".tests"
    names = ["rt_errno::__errno_location"]
    for name in memmap_abi.CALLS:
        names.append("::".join(["libc", *abi["declarations"][name]["modules"], name]))
    if (not diagnostic.returncode or set(actions) != {helper, owner, tests}
            or actions[owner]["errors"] != 9 or actions[helper]["errors"] != 1
            or actions[tests]["unresolved_names"] != ["tempfile"] or actions[tests]["errors"] != 18
            or diagnostic.stderr.count("error: nothing named `tempfile` is in scope") != 18
            or any(diagnostic.stderr.count(f"uses `{s}`, which is foreign and unsafe") != 1 for s in names)):
        raise RuntimeError("review proof results\n" + diagnostic.stderr)
    return diagnostic.stderr


def rattle(ws, expected, abi, errno_label, source):
    label = expected[REQUEST]["label"]
    diagnostic = proof_diagnostics(expected, abi, errno_label)
    return trial(ws, PROGRAM, source, [label, errno_label], diagnostic,
                 tree_hash(ws), checked=label, foreign=True)


def audit(run):
    if os.sysconf("SC_PAGE_SIZE") != memmap_trace.PAGE or any(os.getenv(k) for k in ("LD_PRELOAD", "LD_AUDIT")):
        raise ValueError("need 4 KiB pages and a clean loader environment")
    state = validated(run)
    expected, stub, caller, runtime, abi, helper, errno_label = state
    memmap_abi.headers(abi["declarations"], stub)
    source = CLIENT.read_bytes()
    args = compiler([REQUEST], [REQUEST], expected=expected)
    with (tempfile.TemporaryDirectory() as tmp,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="map_checks_") as ws):
        folder = Path(tmp).resolve(strict=True)
        control = dict(expected, rt_errno={"features": [], "edition": "2024"})
        programs = gnu_boundary.rust_programs(
            folder, REQUEST, PROGRAM, control, stub, caller, source, args,
            prelude=b"use std::io as rt_errno;\n", helpers=[("rt_errno", helper)])
        programs["rattle"] = rattle(Path(ws), expected, abi, errno_label, source)
        memmap_abi.linked(programs)
        for name, program in programs.items():
            memmap_trace.exercise(folder, name, program, runtime)
        measure(programs, b"50000\n", args=["measure", "50000"])
        if state != validated(run) or source != CLIENT.read_bytes():
            raise ValueError("mapping inputs changed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("probe", type=Path, help="completed probe memmap2 --release")
    audit(parser.parse_args().probe.resolve(strict=True))
