"""Build the original linker and a research overlay with one imported encoder."""
import argparse
from collections import Counter
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from integration import REPO, harnesses, support
from measure import digest
from native_release import build
from verified import ROOT, TARGET, WORKSPACE, generation, tree_hash

CASE = ROOT / "audit/link"
LIB = "libbald_relr.so"
EXPORTS = {"bald_relr_encode", "bald_relr_view", "bald_relr_release"}
RPATH = "-Clink-arg=-Wl,--disable-new-dtags,-z,origin,-rpath,$ORIGIN"
IMAGES = ["native", "rust", "rattle", "trace"]


def file_hash(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def reviewed(run):
    units = generation(run, ["bald-elf-relr"])
    unit = units["bald-elf-relr"]
    review = json.loads((CASE / "reviewed.json").read_text())
    if (unit["label"] != review["label"] or unit["features"] or unit["dependencies"]
            or tree_hash(REPO / "crates/bald-elf-relr/src") != review["source"]):
        raise ValueError("re-review the generated and original RELR code")
    files = re.findall(r"^--- a/(.*)$", (CASE / "owner.patch").read_text(), re.M)
    if sorted(files) != sorted(review["host"]) or {f: digest(REPO / f) for f in files} != review["host"]:
        raise ValueError("re-review the ownership patch against the new host")
    return unit


def inputs():
    # Include working-tree changes to the code actually compiled. Omit the
    # Cargo build caches under third-party and all generated translator runs.
    args = ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard",
            "--", ".cargo", "Cargo.lock", "Cargo.toml", "crates", "third-party",
            "rust-toolchain.toml", "scripts/link-ordered.sh", "scripts/symbol-order.py"]
    paths = subprocess.check_output(args, cwd=REPO).split(b"\0")
    h = hashlib.sha256()
    for path in sorted(set(filter(None, paths))):
        p = REPO / os.fsdecode(path)
        if p.is_symlink():
            raise ValueError("unexpected source symlink " + str(p))
        h.update(path + b"\0" + bytes.fromhex(file_hash(p)))
    return dict(workspace=h.hexdigest(), boundary=tree_hash(CASE), cases=digest(ROOT / "fixtures/relr.rs"))


def workspace(work):
    work.mkdir()
    for name in [".cargo", "scripts", "third-party", "LICENSE", "README.md", "assets",
                 "rust-toolchain.toml", "rustfmt.toml", "clippy.toml"]:
        (work / name).symlink_to(REPO / name)
    shutil.copytree(REPO / "crates", work / "crates")
    for f in ["Cargo.toml", "Cargo.lock"]:
        shutil.copyfile(REPO / f, work / f)


def overlay(work):
    workspace(work)
    subprocess.run(["patch", "--batch", "--forward", "-p1", "--fuzz=0", "-i", CASE / "owner.patch"],
                   cwd=work, check=True)
    owner = work / "crates/bald-layout-records/src/relr/owner.rs"
    owner.parent.mkdir(exist_ok=True)
    if owner.exists():
        raise ValueError("owner already exists")
    shutil.copyfile(CASE / "owner.rs", owner)


def proof(directory):
    evidence = {}
    for ext in ["contracts", "theorem", "typing"]:
        f = directory / ("producer." + ext)
        if f.stat().st_size == 0:
            raise ValueError("empty producer proof")
        evidence[ext] = digest(f)
    if digest(directory / "shared") != digest(directory / "shared.unproved"):
        raise ValueError("unexpected status of the optimized image")
    return dict(producer=evidence, specialized_image="unproved", binary=digest(directory / "shared"))


def stage(label, source, extra=None):
    # Rattle embeds the module path. Give identical inputs a stable,
    # content-derived package name, and refuse to replace an existing one.
    with tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="prepare_") as tmp:
        staging = Path(tmp)
        (staging / "src").mkdir()
        (staging / "src/lib.rt").write_text(source)
        if extra is not None:
            for directory in ("specs", "proofs"):
                shutil.copytree(extra / directory, staging / directory)
        build_file = (CASE / "producer.bazel").read_text()
        if build_file.count("@RELR@") != 1:
            raise ValueError("expected a single translated dependency")
        (staging / "BUILD.bazel").write_text(build_file.replace("@RELR@", label))
        expected = tree_hash(staging)
        project = WORKSPACE / f"encoder_{expected}"
        with (WORKSPACE / ".encoder.lock").open("a") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            if not project.exists():
                staging.rename(project)
            if project.is_symlink() or tree_hash(project) != expected:
                raise ValueError("different source at content-derived package")
        return project, expected


def produce(root, label):
    project, expected = stage(label, (CASE / "producer.rt").read_text())
    targets = [f"//{project.name}:{t}" for t in ("producer", "shared")]
    subprocess.run(["bazel", "build", "--jobs=2", *targets], cwd=WORKSPACE, check=True)
    directory = WORKSPACE / "bazel-bin" / project.name
    if tree_hash(project) != expected:
        raise ValueError("producer inputs changed during build")
    evidence = proof(directory)
    shutil.copyfile(directory / "shared", root / "rattle" / LIB)
    print("Producer library checked. Specialized shared image is unproved.", flush=True)
    return evidence


def trace(root):
    # Dlopen by an explicit path relative to this image. Never preload this
    # diagnostic observer into the compiler driver, linked programs or tests.
    cmd = ["cc", "-std=c11", "-O2", "-fPIC", "-shared", "-Wall", "-Wextra", "-Werror",
           f'-DPRODUCER="$ORIGIN/../rattle/{LIB}"', CASE / "trace.c", "-Wl,-z,nodelete",
           f"-Wl,-soname,{LIB}", "-ldl", "-o", root / "trace" / LIB]
    subprocess.run(cmd, check=True)


def control(root):
    args, _, _ = build(["bald-elf-relr"], ["bald_elf_relr"])
    subprocess.run([*args, "--crate-type=cdylib", "-Clink-arg=-Wl,-z,nodelete",
                    f"-Clink-arg=-Wl,-soname,{LIB}", CASE / "control.rs", "-o", root / "rust" / LIB], check=True)
    trace(root)
    with tempfile.TemporaryDirectory(dir=root) as tmp:
        check_owner(Path(tmp), root, args)


def check_owner(folder, root, args, allocator=None):
    cases = (ROOT / "fixtures/relr.rs").read_text()
    if cases.count("fn main() {") != 1 or cases.count("for mode in 0..3") != 1:
        raise ValueError("changed RELR driver")
    # The third mode is AUTH RELR, a separate function outside this interface.
    body = cases.split("fn main() {")[1].replace("for mode in 0..3", "for mode in 0..2")
    driver = (CASE / "check.rs").read_text()
    if allocator is not None:
        shutil.copyfile(allocator / "host.rs", folder / "host.rs")
        shutil.copyfile(allocator / "check.rs", folder / "allocation.rs")
        if driver.count("    cases();") != 1:
            raise ValueError("missing ownership driver entry")
        driver = driver.replace("    cases();", "    allocation::allocations();\n    cases();") + "\nmod allocation;\n"
    (folder / "check.rs").write_text(driver + "\nfn cases() {" + body)
    shutil.copyfile(CASE / "owner.rs", folder / "owner.rs")
    test = folder / "check"
    subprocess.run([*args, folder / "check.rs", "-L", f"native={root}/rust", "-o", test], check=True)
    log = folder / "observations"
    # The allocator probe is a fourth export, deliberately absent from
    # the three-function diagnostic proxy used for real links.
    for name in IMAGES[1:] if allocator is None else ["rust", "rattle"]:
        env = dict(os.environ, LD_LIBRARY_PATH=str(root / name), BALD_AUDIT_EVENTS=str(log))
        print("Checking owner", name, flush=True)
        subprocess.run([test], cwd=folder, env=env, timeout=90, check=True)
    if allocator is not None:
        return
    counts = Counter(line.split()[0] for line in log.read_text().splitlines())
    if counts["encode"] != counts["release"] or counts["encode"] < 256 or counts["view"] < counts["encode"]:
        raise ValueError("incorrect lifetime observations")
    print("Observed ownership operations", dict(counts), flush=True)


def release(root, source, directory, mixed, exports=()):
    # Only the final cargo rustc invocation gets the new native search path.
    # Preserve the release profile, the workspace's function ordering and LTO.
    kind = "rust" if mixed else "native"
    args = ["cargo", "rustc" if mixed else "build", "--locked", "--offline", "-j2", "--release",
            "--target", TARGET, "-p", "bald", "--bin", "bald", "--message-format=json-render-diagnostics"]
    if mixed:
        args += ["--", "-L", f"native={root}/rust", RPATH]
        args.extend(f"-Clink-arg=-Wl,--export-dynamic-symbol={symbol}" for symbol in exports)
    env = dict(os.environ, CARGO_TARGET_DIR=str(directory), CARGO_INCREMENTAL="0")
    with (root / (kind + ".jsonl")).open("x") as log:
        subprocess.run(args, cwd=source, env=env, check=True, stdout=log)
    shutil.copy2(directory / TARGET / "release/bald", root / kind / "bald")
    if mixed:
        for image in ("rattle", "trace"):
            os.link(root / kind / "bald", root / image / "bald")


def symbols(path, *, defined):
    option = "--defined-only" if defined else "--undefined-only"
    out = subprocess.check_output(["nm", "-D", "-g", option, path], text=True)
    return {line.split()[-1] for line in out.splitlines() if line.strip()}


def dynamic(path):
    return subprocess.check_output(["readelf", "-d", path], text=True)


def identity(root):
    # Keep the control and translated program identical down to the last
    # byte, except for the shared object inside each private directory.
    images = {}
    version = None
    for name in IMAGES:
        path = root / name / "bald"
        info = dynamic(path)
        record = {"program": file_hash(path)}
        if name == "native":
            if LIB in info:
                raise ValueError("original program depends on the test image")
        else:
            lib = root / name / LIB
            runtime = dynamic(lib)
            if (f"Library soname: [{LIB}]" not in runtime or "NODELETE" not in runtime
                    or symbols(lib, defined=True) != EXPORTS):
                raise ValueError(f"unexpected shared library ABI in {name}")
            if (not path.samefile(root / "rust/bald") or not EXPORTS.issubset(symbols(path, defined=False))
                    or f"Shared library: [{LIB}]" not in info or "Library rpath: [$ORIGIN]" not in info):
                raise ValueError(f"wrong executable or loader search path for {name}")
            record["library"] = file_hash(lib)
        # Some real driver tests clear this variable. The program must
        # still find exactly the private producer via its own ELF RPATH.
        clean = dict(os.environ)
        clean.pop("LD_LIBRARY_PATH", None)
        clean.pop("LD_PRELOAD", None)
        if name != "native":
            listed = subprocess.check_output([path], env=dict(clean, LD_TRACE_LOADED_OBJECTS="1"), text=True)
            matches = re.findall(r"^\s*libbald_relr\.so => (.*?) \(0x[0-9a-f]+\)", listed, re.M)
            if len(matches) != 1 or not Path(matches[0]).samefile(lib):
                raise ValueError(f"wrong loaded library in {name}")
        result = subprocess.check_output([path, "--version"], cwd=root, env=clean, text=True).strip()
        if version is None:
            version = result
        if not result or result != version:
            raise ValueError("linker versions disagree")
        images[name] = record
    if images["rattle"]["library"] == images["rust"]["library"]:
        raise ValueError("identical producer and control")
    return {"version": version, "images": images}


def publish(root, start, evidence, run):
    if start != inputs():
        raise ValueError("host or boundary changed while building")
    info = identity(root)
    label = reviewed(run)["label"]
    if evidence["binary"] != info["images"]["rattle"]["library"]:
        raise ValueError("different specialized image")
    data = dict(inputs=start, checks=evidence, label=label, **info)
    (root / "linkers.json").write_text(json.dumps(data, sort_keys=True, indent=2) + "\n")
    print(info["version"], json.dumps(info["images"]), flush=True)


def verify(root):
    recorded = json.loads((root / "linkers.json").read_text())
    live = identity(root)
    if (recorded["inputs"] != inputs() or live["images"] != recorded["images"]
            or live["version"] != recorded["version"]
            or recorded["checks"]["binary"] != live["images"]["rattle"]["library"]
            or recorded["checks"]["specialized_image"] != "unproved"):
        raise ValueError("changed host, boundary or binary")
    if "allocator" in recorded["checks"]:
        from host_allocator import check_imports
        check_imports(root, recorded["checks"])
    return recorded


def construct(root, run):
    os.environ["CARGO_NET_OFFLINE"] = "true"
    if not root.is_absolute() or REPO in root.parents:
        raise ValueError("use a fresh directory outside the workspace")
    unit = reviewed(run)
    start = inputs()
    root.mkdir(mode=0o700)
    for name in IMAGES:
        (root / name).mkdir()
    evidence = produce(root, unit["label"])
    control(root)
    with tempfile.TemporaryDirectory(dir=root) as temp:
        release(root, REPO, Path(temp) / "build", False)
    with tempfile.TemporaryDirectory(dir=root) as tmp:
        host = Path(tmp) / "workspace"
        overlay(host)
        release(root, host, Path(tmp) / "build", True)
    with tempfile.TemporaryDirectory(dir=root) as tmp:
        harnesses(root, support(Path(tmp) / "tests"))
    publish(root, start, evidence, run)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path, help="completed generate bald-elf-relr --release run")
    parser.add_argument("output", type=Path, help="new private directory outside the repository")
    args = parser.parse_args()
    construct(args.output.resolve(), args.run)
