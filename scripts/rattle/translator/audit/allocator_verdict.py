"""Check the global allocator with a real hosted program and four explicit axioms."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import host_allocator as host
import link_build as link
from measure import digest
from native_release import build
from verified import WORKSPACE, tree_hash


MAIN = """
#[unconfined]
fn main() {
    let mut sites: Vec<u64> = Vec::new();
    for i in 0..4096u64 { sites.push((4096 - i) * 8); }
    let packed = bald_elf_relr::encode(&mut sites, bald_elf_relr::WordSize::Eight);
    assert!(packed.first().copied() == Some(8));
    assert!(packed.len() == 66);
    assert!(sites.first().copied() == Some(8));
}
"""


def prepare(project, label, args):
    for name in ("specs", "proofs"):
        shutil.copytree(host.ALLOC / name, project / name)
    allowances = project / "specs/Allows.antt"
    source = allowances.read_text()
    if source.count('"bald_relr_encode"') != 1:
        raise ValueError("check the hosted entry point's allowance")
    allowances.write_text(source.replace('"bald_relr_encode"', '"main"'))
    src = project / "src"
    src.mkdir()
    adapter = (host.ALLOC / "adapter.rt").read_text()
    (src / "main.rt").write_text('#![targets("x86_64-linux")]\n' + adapter + MAIN)
    rust = (host.ALLOC / "host.rs").read_text()
    (project / "host.rs").write_text(
        rust + "\n#[global_allocator]\nstatic GLOBAL: bald_bumpalloc::Bump = bald_bumpalloc::Bump;\n")
    library = project / "libbald_allocator.so"
    subprocess.run([*args, "--crate-type=cdylib", "-Clink-arg=-Wl,-soname," + library.name,
                    f"--remap-path-prefix={project}=/producer", project / "host.rs", "-o", library], check=True)
    if link.symbols(library, defined=True) != set(host.ENDPOINTS):
        raise ValueError("unexpected exported allocation functions")
    assumptions = ["producer::" + name for name in host.ENDPOINTS]
    (project / "BUILD.bazel").write_text(f"""
load("@rules_cc//cc:cc_import.bzl", "cc_import")
load("//bazel:rules.bzl", "rattle_binary")
cc_import(name = "host", shared_library = "{library.name}")
rattle_binary(
    name = "producer",
    cc_deps = [":host"],
    deps = ["//library/std", "{label}"],
    axioms = {json.dumps(assumptions)},
    debug_assertions = False,
    const_eval = True,
)
""")


def check(project):
    stamp = tree_hash(project)
    subprocess.run(["bazel", "build", "--jobs=2", "//" + project.name + ":producer"],
                   cwd=WORKSPACE, check=True)
    program = WORKSPACE / "bazel-bin" / project.name / "producer"
    assumptions = program.with_suffix(".verdict.axioms").read_text()
    symbols = re.findall(r"^axiom producer::(\w+), of the symbol \x60(\w+)\x60$", assumptions, re.M)
    if (sorted(symbols) != sorted((s, s) for s in host.ENDPOINTS)
            or len(re.findall("^axiom ", assumptions, re.M)) != len(symbols)):
        raise ValueError("review all assumptions in " + str(program) + ".verdict.axioms")
    env = {k: v for k, v in os.environ.items() if not k.startswith("LD_")}
    loaded = subprocess.check_output([program], env=dict(env, LD_TRACE_LOADED_OBJECTS="1"), text=True)
    libraries = re.findall(r"^\s*libbald_allocator\.so => (.+?) \(0x", loaded, re.M)
    native = project / "libbald_allocator.so"
    if len(libraries) != 1 or digest(Path(libraries[0])) != digest(native):
        raise ValueError("wrong native allocator")
    evidence = {}
    for ext in ["", ".crate.theorem", ".crate.typing", ".verdict", ".verdict.axioms"]:
        item = program.with_suffix(ext)
        if not item.stat().st_size:
            raise ValueError("empty " + str(item))
        evidence[item.name] = digest(item)
    subprocess.run([program], env=env, check=True, timeout=60)
    if (tree_hash(project) != stamp or digest(Path(libraries[0])) != digest(native)
            or any(digest(program.parent / f) != h for f, h in evidence.items())):
        raise ValueError("changed proof or implementation")
    return dict(report=evidence, assumptions=sorted(host.ENDPOINTS), source=stamp, library=digest(native))


def controls(project):
    """A weaker native contract must break the corresponding wrapper proof."""
    tests = [
        ("allocate_zeroed", "src/main.rt", "allocator.lent_zeros specs.host_heap",
         "allocator.lent_bytes specs.host_heap", "the two types first differ"),
        ("reallocate", "specs/Lib.antt",
         "(fgiven (p.address ≡ 0)\n        (allocator.lent_with host_heap old size prefix ⋆ freeable old size align))",
         "(ftruth (p.address ≡ 0))", "the two sides are"),
    ]
    proof = (project / "proofs/Allocator.antt").read_text().splitlines()
    for method, filename, before, after, message in tests:
        with tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="contract_") as tmp:
            candidate = Path(tmp)
            shutil.copytree(project, candidate, dirs_exist_ok=True)
            changed = candidate / filename
            code = changed.read_text()
            if code.count(before) != 1:
                raise ValueError("unexpected source for " + method)
            changed.write_text(code.replace(before, after))
            label = f"//{candidate.name}:producer"
            result = subprocess.run(["bazel", "build", "--jobs=2", label], cwd=WORKSPACE,
                                    text=True, stderr=subprocess.STDOUT, stdout=subprocess.PIPE)
            log = result.stdout
            failures = re.findall(r"^error: (.+)$", log, re.M)
            lines = re.findall(r"^\s*--> " + re.escape(candidate.name) + r"/proofs/Allocator\.antt:(\d+):", log, re.M)
            if (not result.returncode or "Checking the theorem of " + label not in log
                    or len(failures) != 1 or message not in failures[0] or len(lines) != 1):
                raise ValueError(log)
            theorem = next((t for t in reversed(proof[:int(lines[0])])
                            if t.startswith("  pub impl-Allocator-for-Host-")), None)
            if theorem != f"  pub impl-Allocator-for-Host-{method}-by_hand :":
                raise ValueError("different proof failed\n" + log)
            print("Confirmed rejection of the weakened contract for", method, file=sys.stderr)


def exercise(label):
    before = tree_hash(host.ALLOC)
    args, _, _ = build(["bald-bumpalloc"], ["bald_bumpalloc"])
    with tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="hosted_") as tmp:
        project = Path(tmp)
        prepare(project, label, args)
        data = check(project)
        controls(project)
        if tree_hash(project) != data["source"]:
            raise ValueError("control changed the hosted program")
    if tree_hash(host.ALLOC) != before:
        raise ValueError("allocator changed during verdict")
    return data


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path)
    cli = parser.parse_args()
    print(json.dumps(exercise(link.reviewed(cli.run)["label"]), sort_keys=True))
