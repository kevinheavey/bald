"""Check both boolean instantiations and inspect the optimized implementations."""
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import tempfile

from dispatch import instructions
from research import binary
from verified import ROOT, TARGET, WORKSPACE, package


def stage():
    command = ["cargo", "test", "-j1", "--locked", "boolean::tests::stage_boolean_family",
               "--", "--ignored", "--exact", "--show-output"]
    completed = subprocess.run(command, cwd=ROOT, stdout=subprocess.PIPE, text=True)
    print(completed.stdout, flush=True)
    completed.check_returncode()
    rows = re.findall(r"^boolean evidence (\w+) ([a-f0-9]{64}) (\S+)$", completed.stdout, re.M)
    if sorted(row[0] for row in rows) != ["consumer", "middle", "settings"]:
        raise ValueError("missing graph")
    files = ROOT / "fixtures/boolean"
    for name, digest, label in rows:
        package(label, name)
        path = files / ("provider.rs" if name == "settings" else f"{name}.rs")
        if sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError("stale Rust control")
    return files, {name: label for name, _, label in rows}


def code(path):
    symbols = subprocess.check_output(["nm", "--defined-only", "-C", path], text=True)
    functions = {}
    for name in ("reversed", "untouched"):
        matches = re.findall(rf"^[0-9a-f]+ [tT] ((?:consumer::)?{name})$", symbols, re.M)
        if len(matches) != 1:
            raise ValueError((name, [s for s in symbols.splitlines() if name in s]))
        body = instructions(path, matches[0])
        print(name, body, flush=True)
        # Either swap the source and copy it, or copy and swap the result.
        # Both register allocations have exactly one 32-bit swap.
        asm = tuple(" ".join(line.split()) for line in body)
        valid = {("mov eax,edi", "ret")}
        if name == "reversed":
            valid = {("mov eax,edi", "bswap eax", "ret"),
                     ("bswap edi", "mov rax,rdi", "ret"), ("bswap edi", "mov eax,edi", "ret")}
        if asm not in valid:
            raise ValueError(("unexpected dispatch", asm))
        functions[name] = body
    return functions


def main():
    files, labels = stage()
    with (tempfile.TemporaryDirectory() as build,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="selector_") as folder):
        client = (files / "client.rs").read_bytes()
        rustc = ["rustc", "--edition=2024", "-O", "--target", TARGET, "-L", f"dependency={build}"]
        dependency = []
        for name in ("settings", "middle", "consumer"):
            lib = Path(build) / f"lib{name}.rlib"
            source = files / ("provider.rs" if name == "settings" else f"{name}.rs")
            subprocess.run([*rustc, *dependency, "--crate-name", name, "--crate-type=rlib",
                            source, "-o", lib], check=True)
            dependency = ["--extern", f"{name}={lib}"]
        rust = Path(build) / "rust"
        subprocess.run([*rustc, *dependency, "-", "-o", rust], input=client, check=True)
        translated, proved = binary(Path(folder), "select_modes", client, [labels["consumer"]])
        observations = []
        for program in (rust, translated):
            for _ in range(2):
                result = subprocess.run([program], check=True, capture_output=True)
                if result.stderr or not re.fullmatch(rb"8192 \d+\n", result.stdout):
                    raise ValueError((result.stdout, result.stderr))
                observations.append(result.stdout)
            code(program)
        if len(set(observations)) != 1:
            raise ValueError(observations)
        for name, label in labels.items():
            package(label, name)
        print("both instantiations matched twice", observations[0].decode().strip(), "verdict", proved)


if __name__ == "__main__":
    main()
