"""Check an actual safe round trip through the translated split-name API."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from dialects import check_mir
from verified import ROOT, TARGET, WORKSPACE, package, tree_hash

PROOFS = ROOT / "audit/name_ptr"
CALLER = ROOT / "audit/name_ptr_client"
DRIVER = ROOT / "fixtures/reach/name_ptr.rs"
NAME = "bald_global_name"
CRATE = NAME.replace("_", "-")
RUST = ROOT.parents[2] / "crates" / CRATE / "src/lib.rs"


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def published(run):
    run = run.resolve(strict=True)
    record = json.loads((run / "invocation.json").read_bytes())
    path = run / "plan.json"
    if (run.name != record["id"] or record["args"][0] != "build" or record["status"] != "succeeded"
            or digest(path) != record["sha256"]["plan.json"]):
        raise ValueError(f"expected successful build report at {run}")
    plan = json.loads(path.read_bytes())
    p = plan["packages"][CRATE]
    if (plan["target"] != TARGET or plan["action"] != "build" or CRATE not in plan["roots"]
            or p["classification"] != "manual" or not p["eligible"] or p["dependencies"]):
        raise ValueError("expected a contracted standalone library")
    directory = package(p["label"], NAME)
    contract, = [x for x in p["transformations"] if x.get("rule") == "explicit-contracts"]
    helper, = [x for x in p["transformations"] if x.get("kind") == "native slice start helper"]
    template = (ROOT / "src/slice_start/SliceStart.antt").read_text()
    generated = template.replace("Rattle.TRANSLATED.", f"Rattle.{NAME}.")
    if (digest(PROOFS / "contracts.json") != contract["manifest_sha256"]
            or digest(RUST) != contract["original_sha256"]
            or digest(directory / "src/lib.rt") != contract["annotated_sha256"]
            or sha256(generated.encode()).hexdigest() != helper["proof_sha256"]
            or digest(directory / "proofs/SliceStart.antt") != helper["proof_sha256"]
            or digest(ROOT / "src/slice_start/start.rt") != helper["source_sha256"]):
        raise ValueError("stale source or contracts")
    for name, expected in contract["files"].items():
        local = "LICENSE" if name == "LICENSE.contracts" else name
        if digest(PROOFS / local) != expected or digest(directory / name) != expected:
            raise ValueError(f"stale proof input {name}")
    print("Verified published package", p["label"], flush=True)
    return directory


def dialects(directory, root):
    """Test the helper's generic bound separately from its proof and the u8 client."""
    helper = (directory / "src/__rattle_slice_start.rt").read_text()
    if helper != (ROOT / "src/slice_start/start.rt").read_text() or helper.count("#![dialect(Rattle)]") != 1:
        raise ValueError("unexpected slice helper")
    compat = helper.replace("#![dialect(Rattle)]", "#![dialect(Rust)]")
    optout = compat.replace("address<'a, T>", "address<'a, T: ?Drop>")
    generic = "pub fn expose<T>(x: &[T]) -> ::core::ptr::NonNull<T> { start::address(x) }"
    byte = "pub fn byte(x: &[u8]) -> ::core::ptr::NonNull<u8> { start::address(x) }"
    for mode, source, caller, error in [
        ("native", helper, generic, None),
        ("byte", compat, byte, None),
        ("bound", compat, generic, "`T` doesn't implement `Drop`"),
        ("optout", optout, generic, "the only optional bound is the dialect's `?Sized`"),
    ]:
        folder = root / f"mir_{mode}"
        folder.mkdir()
        (folder / "start.rt").write_text(source)
        (folder / "lib.rt").write_text(f"#![dialect(Rattle)]\nmod start;\n{caller}\n")
        blame = "start.rt" if mode == "optout" else "lib.rt"
        check_mir(folder / "lib.rt", "view", 2024, reject=(blame, {error: 1}) if error else None)
    print("MIR accepted the native generic helper and Rust-dialect byte call. "
          "The Rust dialect requires Drop and rejects ?Drop.", flush=True)


def native(root, client):
    src = root / "native.rs"
    src.write_text(RUST.read_text() + "\nmod client {\n" + client + "\n}\nfn main() { client::run(); }\n")
    binary = root / "native"
    subprocess.run(["rustc", "--edition=2024", "--target", TARGET, "--cfg", "native_client",
                    "-Copt-level=3", src, "-o", binary], check=True)
    subprocess.run([binary], check=True, timeout=15)
    print("Rust passed 2,279 starts, lengths and unsafe read-backs", flush=True)


def assembly(binary, function):
    symbol = NAME + "::" + function
    dump = subprocess.check_output(
        ["objdump", "-Cd", "-M", "intel", "--no-show-raw-insn", "--disassemble=" + symbol, binary], text=True
    )
    if f"<{symbol}>:" not in dump:
        raise ValueError(f"missing symbol {symbol}")
    code = []
    for line in dump.split(f"<{symbol}>:", 1)[1].splitlines():
        if match := re.fullmatch(r"\s*([a-f0-9]+):\s+(.+)", line):
            code.append((match[1], " ".join(match[2].split())))
    return code


def machine_code(binary):
    start = assembly(binary, "client::start_address")
    if [op for _, op in start[:2]] != ["mov rax,rdi", "ret"]:
        raise ValueError(f"review changed optimized slice start {start[:4]}")
    for function in ("client::split", "roundtrip"):
        code = assembly(binary, function)
        # On success the low half of the input length is the full length.
        # Require the same straight-line path for the split and full read-back.
        if (len(code) < 6 or [op for _, op in code[:2]] != ["mov edx,esi", "cmp rdx,rsi"]
                or code[2][1].split()[:2] != ["jne", code[5][0]]
                or [op for _, op in code[3:5]] != ["mov rax,rdi", "ret"]):
            raise ValueError(f"review changed optimized code in {function} {code[:7]}")
    print("Rattle -O3 split and read-back both retain just the u32 overflow branch.", flush=True)


def build(root, package_dir, client, mode):
    project = root / mode
    shutil.copytree(package_dir, project)
    src = project / "src/lib.rt"
    body = src.read_text()
    if mode in ("checked", "bad_bytes"):
        body += "\n" + (CALLER / "roundtrip.rt").read_text()
        shutil.copyfile(CALLER / "Caller.antt", project / "proofs/Caller.antt")
        with (project / "proofs/Lib.antt").open("a") as index:
            index.write(f"pub mod Caller\npub from Rattle.{NAME}.crate.proofs.Caller use *\n")
    if mode == "checked":
        src.rename(project / "src/main.rt").write_text(body + "\nmod client;\nfn main() { client::run(); }\n")
        (project / "src/client.rs").write_text(client)
        (project / "BUILD.bazel").write_text(f'''load("//bazel:rules.bzl", "rattle_binary")
rattle_binary(
    name = "{NAME}",
    crate_edition = "2024",
    const_eval = True,
    debug_assertions = False,
    o3 = True,
    deps = ["//library/std"],
)
''')
    else:
        old, bad, proof = {
            "bad_len": ("result.1 ≡ length name.now", "result.1 ≡ length name.now + 1", "Constructor"),
            "bad_get": ("self.start.as_ptr(), len as usize", "self.start.as_ptr(), 0", "Getter"),
            "bad_address": ("(pointer_of (slice_start name-mir)).address",
                            "(pointer_of (slice_start name-mir)).address + 1", "Constructor"),
            "bad_bytes": ("result.now ≡ bytes.now", "result.now ≡ []", "Caller"),
        }[mode]
        if body.count(old) != 1:
            raise ValueError(f"cannot locate {mode} mutation")
        src.write_text(body.replace(old, bad))
    label = f"//{root.name}/{mode}:{NAME}"
    before = tree_hash(project)
    p = subprocess.run(["bazel", "build", "--jobs=2", label], cwd=WORKSPACE,
                       text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if tree_hash(project) != before:
        raise RuntimeError("Rattle inputs changed during the build")
    if mode != "checked":
        expected = [f"Checking the theorem of {label} failed", f"/{mode}/proofs/{proof}.antt:", "error:"]
        if p.returncode == 0 or not all(piece in p.stdout for piece in expected):
            raise RuntimeError(f"expected the {proof} proof to fail\n{p.stdout}")
        print(f"Rattle rejected {mode} in the {proof} proof", flush=True)
        return
    if p.returncode:
        raise RuntimeError(p.stdout)
    binary = WORKSPACE / "bazel-bin" / root.name / mode / NAME
    if not binary.with_suffix(".verdict").is_file() or binary.with_suffix(".verdict.axioms").exists():
        raise RuntimeError("missing verdict or unexpected axioms")
    subprocess.run([binary], check=True, timeout=15)
    print("Rattle passed 2,279 starts, lengths and byte-for-byte round trips", flush=True)
    machine_code(binary)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run", type=Path, default=ROOT / "target/selection")
    directory = published(parser.parse_args().run)
    client = DRIVER.read_text()
    with tempfile.TemporaryDirectory(prefix="name_ptr_", dir=WORKSPACE) as tmp:
        root = Path(tmp)
        dialects(directory, root)
        native(root, client)
        for mode in ("checked", "bad_len", "bad_address", "bad_get", "bad_bytes"):
            build(root, directory, client, mode)


if __name__ == "__main__":
    main()
