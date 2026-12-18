"""Read fresh development MIR from this proof run or ask Cargo for it."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]


def check(condition, why):
    if not condition:
        raise ValueError(why)


def functions(text):
    text = re.sub(r"\{closure@[^}]+\}", "Closure", text)
    funcs = {}
    for header, body in re.findall(r"^((?:fn|const) [^\n]+?) \{\n(.*?)^\}", text, re.MULTILINE | re.DOTALL):
        blocks = {}
        for i, lines in re.findall(r"^    bb(\d+): \{\n(.*?)^    \}", body, re.MULTILINE | re.DOTALL):
            check(int(i) not in blocks, f"duplicate bb{i}")
            check(all(line.endswith(";") for line in lines.splitlines()), f"bad instruction in bb{i}")
            instructions = [line.strip().removesuffix(";") for line in lines.splitlines()]
            blocks[int(i)] = instructions
        if blocks:
            check(header not in funcs or funcs[header] == blocks, f"ambiguous MIR definition: {header}")
            funcs[header] = blocks
    return funcs


def graphs(raw):
    return {h.split("(")[0][3:]: g for h, g in functions(raw).items() if h.startswith("fn ")}


def declarations(crate, name, pod=False):
    src = (ROOT / f"crates/bald-{crate}/src/lib.rs").read_text()
    m = re.search(rf"pub struct {name} \{{(.*?)\n\}}", src, re.S)
    check(m and (not pod or src[:m.start()].endswith("#[repr(C)]\n")), name)
    return re.findall(r"^    pub (\w+): (\w+)", m[1], re.M)


def emit_mir(package, path):
    if directory := os.environ.get("BALD_MIR_DIR"):
        files = list(Path(directory).glob(f"{package}.*.mir"))
        if len(files) == 1:
            shutil.copyfile(files[0], path)
            return
    # A warm build can skip rustc, or build both host and target copies.
    # Standalone checks also need a fresh per-package compilation.
    subprocess.run(["cargo", "rustc", "--locked", "--lib", "-p", package,
                    "--", f"--emit=mir={path}"], cwd=Path(__file__).resolve().parents[1], check=True)


if __name__ == "__main__":
    package, output = sys.argv[1:]
    emit_mir(package, output)
