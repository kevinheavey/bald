"""Run the mixed linker with both producers allocating through Bald's actual Bump."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import link_build as link
from measure import digest
from native_release import build
from verified import ROOT, WORKSPACE, tree_hash

ALLOC = ROOT / "audit/allocator"
ENDPOINTS = ["bald_allocate", "bald_zeroed", "bald_resize", "bald_free"]
EXTRA = "bald_test_memory"


def flags():
    return [f"-Clink-arg=-Wl,--export-dynamic-symbol={symbol}" for symbol in ENDPOINTS]


def source():
    # Reuse the reviewed three exports and the opaque owner. A plain
    # Rattle root confines effects in the host allocator methods.
    code = (link.CASE / "producer.rt").read_text()
    replacements = [
        ("#![dialect(Rust)]\n", ""),
        ("use std::alloc::Heap;\n\n#[global_allocator]\nstatic HEAP: Heap = Heap;",
         (ALLOC / "adapter.rt").read_text().rstrip()),
        ("pub struct Encoded {", "#[derive(Drop)]\npub struct Encoded {"),
        ("pub extern \"C\" fn bald_relr_encode(", "#[unconfined]\npub extern \"C\" fn bald_relr_encode("),
    ]
    for pattern, replacement in replacements:
        if code.count(pattern) != 1:
            raise ValueError("changed host template")
        code = code.replace(pattern, replacement)
    return code


def runtime(project, expected, dest):
    label = "//" + project.name + ":shared"
    subprocess.run(["bazel", "build", "--jobs=2", label], cwd=WORKSPACE, check=True)
    path = WORKSPACE / "bazel-bin" / project.name
    if tree_hash(project) != expected or digest(path / "shared") != digest(path / "shared.unproved"):
        raise ValueError("changed producer or unexpected image status")
    shutil.copyfile(path / "shared", dest)


def obligations(project, log):
    # rattle_join specializes code and does not require the theorem.
    # Require the producer proof independently before making the image.
    result = subprocess.run(["bazel", "build", "--jobs=2", "//" + project.name + ":producer"],
                            cwd=WORKSPACE, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log.write_text(result.stdout)
    if result.returncode:
        raise RuntimeError("allocator proof failed, see " + str(log))


def control(folder, root, args, extra):
    (folder / "control.rs").write_text((link.CASE / "control.rs").read_text() + "\nmod adapter;\n")
    adapter = (ALLOC / "control.rs").read_text()
    if extra:
        adapter += "\n" + (ALLOC / "probe.rs").read_text()
    (folder / "adapter.rs").write_text(adapter)
    # A random absolute source path ends up in panic locations and moves
    # neighboring functions. Use a stable spelling for the timed control.
    subprocess.run([*args, "--crate-type=cdylib", "-Clink-arg=-Wl,-z,nodelete",
                    f"-Clink-arg=-Wl,-soname,{link.LIB}", f"--remap-path-prefix={folder}=/producer",
                    folder / "control.rs", "-o", root / "rust" / link.LIB], check=True)


def build_images(root, label):
    import allocator_verdict

    fingerprint = tree_hash(ALLOC)
    code = source()
    project, expected = link.stage(label, code, ALLOC)
    error_log = root / "allocator-theorem.log"
    obligations(project, error_log)
    library = root / "rattle" / link.LIB
    runtime(project, expected, library)
    strict = link.proof(WORKSPACE / "bazel-bin" / project.name)
    if strict["binary"] != digest(library):
        raise ValueError("different image after proof")
    hosted = allocator_verdict.exercise(label)
    args, _, _ = build(["bald-elf-relr"], ["bald_elf_relr"])
    with tempfile.TemporaryDirectory(dir=root) as tmp:
        control(Path(tmp), root, args, False)
    link.trace(root)
    # Probe builds have one more entry point for zero, resize and failure
    # tests. Neither the ordinary executable nor the timed image has it.
    tested, key = link.stage(label, code + "\n" + (ALLOC / "probe.rt").read_text(), ALLOC)
    with tempfile.TemporaryDirectory(dir=root) as tmp:
        folder = Path(tmp)
        for name in ["rattle", "rust"]:
            (folder / name).mkdir()
        args, _, _ = build(["bald-elf-relr", "bald-bumpalloc"], ["bald_elf_relr", "bald_bumpalloc"])
        runtime(tested, key, folder / "rattle" / link.LIB)
        control(folder, folder, args, True)
        for name in ["rattle", "rust"]:
            so = folder / name / link.LIB
            if (link.symbols(so, defined=True) != link.EXPORTS | {EXTRA}
                    or not set(ENDPOINTS).issubset(link.symbols(so, defined=False))):
                raise ValueError("incorrect probe ABI")
        link.check_owner(folder, folder, args + flags(), ALLOC)
    if fingerprint != tree_hash(ALLOC):
        raise ValueError("allocator changed during build")
    return dict(allocator=fingerprint, hosted=hosted, log=digest(error_log), foreign=ENDPOINTS,
                package=expected, **strict)


def check_imports(root, checks):
    if (checks["allocator"] != tree_hash(ALLOC) or checks["log"] != digest(root / "allocator-theorem.log")
            or checks["foreign"] != ENDPOINTS or checks["hosted"]["assumptions"] != sorted(ENDPOINTS)
            or set(checks["producer"]) != {"contracts", "theorem", "typing"}
            or set(checks["hosted"]["report"]) != {"producer", "producer.crate.theorem", "producer.crate.typing",
                                                    "producer.verdict", "producer.verdict.axioms"}):
        raise ValueError("allocator source, checks or imports changed")
    if not set(ENDPOINTS).issubset(link.symbols(root / "rattle/bald", defined=True)):
        raise ValueError("missing Bump exports")
    for name in ["rattle", "rust"]:
        imported = link.symbols(root / name / link.LIB, defined=False)
        if {s for s in imported if s.startswith("bald_")} != set(ENDPOINTS):
            raise ValueError("missing Bump imports")


def add_host(work):
    main = work / "crates/bald/src/main.rs"
    host = main.with_name("rattle_allocator.rs")
    if host.exists() or main.read_text().count("static GLOBAL: bald_bumpalloc::Bump = bald_bumpalloc::Bump;") != 1:
        raise ValueError("re-review Bald's allocator")
    shutil.copyfile(ALLOC / "host.rs", host)
    main.write_text(main.read_text() + "\nmod rattle_allocator;\n")


def construct(root, run):
    import allocator_meter
    import joined

    os.environ["CARGO_NET_OFFLINE"] = "true"
    if not root.is_absolute() or link.REPO in root.parents:
        raise ValueError("choose a fresh directory outside the repository")
    unit = link.reviewed(run)
    start = link.inputs()
    root.mkdir(mode=0o700)
    for name in link.IMAGES:
        (root / name).mkdir()
    evidence = build_images(root, unit["label"])
    with tempfile.TemporaryDirectory(dir=root) as temp:
        target = Path(temp) / "build"
        link.release(root, link.REPO, target, False)
        allocator_meter.build(root, link.REPO, target, False)
    with tempfile.TemporaryDirectory(dir=root) as tmp:
        host = Path(tmp) / "workspace"
        link.overlay(host)
        add_host(host)
        target = Path(tmp) / "build"
        link.release(root, host, target, True, ENDPOINTS)
        allocator_meter.build(root, host, target, True)
        joined.build(root, host, target, evidence)
    with tempfile.TemporaryDirectory(dir=root) as tmp:
        link.harnesses(root, link.support(Path(tmp) / "tests"))
    check_imports(root, evidence)
    link.publish(root, start, evidence, run)
    allocator_meter.record(root)
    joined.verify(root, link.verify(root))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path)
    parser.add_argument("output", type=Path)
    opts = parser.parse_args()
    construct(opts.output.resolve(), opts.run)
