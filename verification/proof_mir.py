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


def walk(g, start, cuts, tests, actions=None):
    """Compose branch decisions to the next cut, including every nested fork."""
    actions = actions or {}

    def visit(pc, env, path):
        if pc in cuts:
            return cuts[pc]
        check(pc not in path, ("uncut cycle", pc))
        bb = g[pc]
        env = env.copy()
        for s in bb[:-1]:
            if m := re.fullmatch(r"(_\d+) = (?:const (true|false)|copy (_\d+))", s):
                if m[2]:
                    env[m[1]] = int(m[2] == "true")
                elif m[3] in env:
                    env[m[1]] = env[m[3]]
        last = bb[-1]

        def follow(n):
            return visit(int(n), env, path + [pc])

        if last.startswith("switchInt("):
            edges = dict(re.findall(r"(\d+|otherwise): bb(\d+)", last))

            def branch(v):
                return follow(edges.get(str(v), edges["otherwise"]))

            key = re.search(r"switchInt\((?:copy |move )?([^)]*)\)", last)[1]
            test = tests.get(pc, env.get(key))
            check(test is not None, ("untranslated test", pc, last))
            if isinstance(test, int):
                result = branch(test)
            else:
                test, positive, negative = test if isinstance(test, tuple) else (test, 1, 0)
                yes, no = branch(positive), branch(negative)
                result = yes if yes == no else f"(if {test} then {yes} else {no})"
        else:
            edge = re.search(r"(?:return: |success: |goto -> )bb(\d+)", last)
            check(edge, ("untranslated terminator", pc, last))
            result = follow(edge[1])
        if pc in actions:
            value = actions[pc]
            if callable(value):
                value = value(path)
            result = value + " (" + result + ")"
        return result

    return visit(start, {}, [])
