"""Exercise ownership transfers from the actual generated package."""
import re
from hashlib import sha256
from pathlib import Path
import subprocess
import tempfile

from dispatch import instructions
from research import binary
from verified import ROOT, TARGET, WORKSPACE, package


def inspect_detach(base, name, src, translated, obj):
    # Rust eliminates this call in the client. Inspect its public definition.
    subprocess.run([*base, "--crate-name", name, "--crate-type=lib", "--emit=obj",
                    src, "-o", obj], check=True)
    for kind, artifact in [("Rust", obj), ("Rattle", translated)]:
        body = [" ".join(op.split()) for op in instructions(artifact, f"{name}::detach")]
        if body != ["mov rax,rdi", "ret"]:
            raise ValueError(f"unexpected {kind} allocation handoff {body}")
        print(kind, "detach", body)


def inspect_buffers(base, name, src, translated, obj):
    subprocess.run([*base, "--crate-name", name, "--crate-type=lib", "--emit=obj",
                    src, "-o", obj], check=True)
    # Rust writes Result through an output parameter, Rattle returns it
    # in registers. Check the whole path including any length failure.
    arrays = {
        "Rust": ["xor ecx,ecx", "cmp rdx,0x8000", "cmove rdx,rsi", "cmovne rcx,rsi",
                 "mov rax,rdi", "mov QWORD PTR [rdi+0x8],rdx", "mov QWORD PTR [rdi],rcx", "ret"],
        "Rattle": ["cmp rsi,0x8000", "mov rdx,rdi", "cmovne rdx,rsi",
                   "mov eax,0x0", "cmovne rax,rdi", "ret"],
    }
    for kind, artifact in [("Rust", obj), ("Rattle", translated)]:
        def body(function):
            return [" ".join(op.split()) for op in instructions(artifact, f"{name}::{function}")]
        array = body("array")
        view = body("view")
        if (array != arrays[kind] or view[-1:] != ["ret"]
                or sorted(view[:-1]) != ["mov rax,rdi", "mov rdx,rsi"]):
            raise ValueError(("recheck allocation and copy behavior", kind, array, view))
        print(kind, "array", array, "view", view)


def inspect_arguments(base, name, src, translated, obj):
    subprocess.run([*base, "--crate-name", name, "--crate-type=lib", "--emit=obj",
                    src, "-o", obj], check=True)
    for kind, artifact in [("Rust", obj), ("Rattle", translated)]:
        body = [" ".join(op.split()) for op in instructions(artifact, f"{name}::parts")]
        if body[-1:] != ["ret"] or sorted(body[:-1]) != ["mov rax,rdi", "mov rdx,rsi"]:
            raise ValueError(("unexpected pointer and length handoff", kind, body))
        print(kind, "parts", body)


def check(fixture, test, name, driver, expected):
    command = ["cargo", "test", "-j1", "--locked", f"{fixture}::tests::{test}",
               "--", "--ignored", "--exact", "--show-output"]
    staged = subprocess.run(command, cwd=ROOT, stdout=subprocess.PIPE)
    print(staged.stdout.decode(), flush=True)
    staged.check_returncode()
    match, = re.findall(rb"^" + name.encode() + rb" evidence ([a-f0-9]+) (\S+)$", staged.stdout, re.M)
    label = match[1].decode()
    package(label, name)
    src = ROOT / "fixtures" / fixture / "lib.rs"
    if match[0].decode() != sha256(src.read_bytes()).hexdigest():
        raise ValueError("stale Rust control")
    client = (src.parent / driver).read_bytes()
    with (tempfile.TemporaryDirectory() as rust_dir,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="ownership_") as stage):
        lib = Path(rust_dir) / f"lib{name}.rlib"
        rust = Path(rust_dir) / "reference"
        base = ["rustc", "--edition=2024", "-O", "--target", TARGET]
        subprocess.run([*base, "--crate-name", name, "--crate-type=rlib", src, "-o", lib], check=True)
        subprocess.run([*base, "--extern", f"{name}={lib}", "-", "-o", rust], input=client, check=True)
        translated, proved = binary(Path(stage), f"transfer_{name}", client, [label])
        if fixture == "box_slice":
            inspect_detach(base, name, src, translated, rust.with_suffix(".o"))
        if fixture == "buffers":
            inspect_buffers(base, name, src, translated, rust.with_suffix(".o"))
        if fixture == "slice_params":
            inspect_arguments(base, name, src, translated, rust.with_suffix(".o"))
        for program in (rust, translated):
            for _ in range(2):
                run = subprocess.run([program], check=True, capture_output=True)
                if run.stdout != expected or run.stderr:
                    raise ValueError(f"unexpected transfer observation from {program}")
        package(label, name)
        print(fixture, expected.decode().strip(), "matched twice, verdict", proved)


def main():
    check("slice_params", "stage_arguments", "span_args", "main.rs", b"raw slice calls\n")
    check("buffers", "stage_buffers", "buffers", "main.rs", b"array and cell conversions\n")
    check("drop_slices", "stage_cleanup", "cleanup", "main.rs", b"ordered destruction\n")
    check("box_slice", "stage_transfer", "payload", "client.rs", b"global ownership transferred\n")


if __name__ == "__main__":
    main()
