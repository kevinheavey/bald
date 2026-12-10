"""Compare ordered Wasm wraps with pinned wasm-ld, including archive extraction and execution."""

import argparse
from itertools import product
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from reference_lld import EXE, reference_lld


def compile_object(work, bits, name, source, *flags):
    path = work / (name + ".o")
    subprocess.run(["clang", f"--target=wasm{bits}", "-O1", *flags, "-x", "c", "-c", "-", "-o", path],
                   input=source, text=True, check=True)
    return path.name


def execute(samples):
    js = """
const fs = require("node:fs");
for (const [path, expected] of JSON.parse(fs.readFileSync(0, "utf8"))) {
    const module = new WebAssembly.Module(fs.readFileSync(path));
    const value = new WebAssembly.Instance(module, {env: {d: () => 100}}).exports.run();
    if (value !== expected) throw Error(JSON.stringify({path, value, expected}));
}
"""
    subprocess.run(["node", "-e", js], input=json.dumps(samples), text=True, check=True, timeout=120)


def spell(history):
    words = []
    for i, name in enumerate(history):
        forms = ([f"--wrap={name}"], ["-wrap", name], ["--wrap", name], [f"-wrap={name}"])
        words.extend(forms[i % 4])
    return words


def archive_order_survey(work, commands):
    inventory = Path(__file__).resolve().parents[1] / "crates/bald-wasm-args/tests/data/option-effects.txt"
    known = {word for line in inventory.read_text().splitlines()
             if (parts := line.split()) and parts[0] == "symbol-wrapping" for word in parts[1:]}
    words = {word.split("=")[0] for word in spell(("a",) * 4) if word.startswith("-")}
    if known != words:
        raise ValueError(("wrap spelling inventory changed", known ^ words))
    histories = [h for length in range(4) for h in product(("a", "d", "absent"), repeat=length)]
    histories.extend([("absent", "d", "a", "d"), ("d", "a", "d", "a")])
    count = 0
    for bits in (32, 64):
        caller = compile_object(work, bits, "caller", "int a(void); int run(void){return a();}")
        wa = compile_object(work, bits, "wrap_a", "int d(void); int __wrap_a(void){return d()+10;}")
        wd = compile_object(work, bits, "wrap_d", "int __wrap_d(void){return 3;}")
        archive = "wrap.a"
        subprocess.run(["llvm-ar", "rcs", archive, wd, wa], cwd=work, check=True)
        samples = []
        for eager in (False, True):
            src = "int a(void){return 9;}" + ("int d(void){return 100;}" if eager else "")
            original = compile_object(work, bits, "real", src)
            for history, archive_first in product(histories, (False, True)):
                # Only the first occurrence gets a decision. Extracting wrap_a introduces d.
                selected = []
                for name in dict.fromkeys(history):
                    if name == "a" or name == "d" and (eager or "a" in selected):
                        selected.append(name)
                expected_value = (13 if "d" in selected else 110) if "a" in selected else 9
                providers = [archive, caller, original] if archive_first else [caller, original, archive]
                for command in commands:
                    count += 1
                    output = work / f"archive-{count}.wasm"
                    report = work / "why.txt"
                    report.unlink(missing_ok=True)
                    args = [*command, f"-mwasm{bits}", "--no-entry", "--export=run", "--allow-undefined",
                            "--why-extract=why.txt", *spell(history), *providers, "-o", output]
                    run = subprocess.run(args, cwd=work, text=True, capture_output=True, timeout=30)
                    rows = ["reference\textracted\tsymbol",
                            *(f"<internal>\t{archive}(wrap_{n}.o)\t__wrap_{n}" for n in selected)]
                    if run.returncode or run.stderr or report.read_text().splitlines() != rows:
                        raise ValueError((command, bits, eager, history, archive_first, run.stderr, rows,
                                          report.read_text() if report.exists() else None))
                    samples.append([str(output), expected_value])
        execute(samples)
    return count


def synthetic_alias_survey(work, commands):
    samples = []
    for bits in (32, 64):
        original = compile_object(work, bits, "original", "int a(void){return 9;} int run(void){return 1;}")
        for alias in ("__real_a", "__wrap_a"):
            # Neither eager object nor archive defines or references the alias itself.
            provider = "__wrap_" + alias
            nested = compile_object(work, bits, "nested", f"int {provider}(void){{return 29;}}")
            subprocess.run(["llvm-ar", "rcs", "nested.a", nested], cwd=work, check=True)
            for original_first in (False, True):
                history = ("a", alias) if original_first else (alias, "a")
                expected = ["reference\textracted\tsymbol"]
                if original_first:
                    expected.append(f"<internal>\tnested.a(nested.o)\t{provider}")
                for command in commands:
                    output = work / f"alias-{len(samples)}.wasm"
                    report = work / "alias-report.txt"
                    report.unlink(missing_ok=True)
                    run = subprocess.run([*command, f"-mwasm{bits}", "--no-entry", "--export=run",
                                          "--why-extract=alias-report.txt", *spell(history),
                                          original, "nested.a", "-o", output],
                                         cwd=work, text=True, capture_output=True, timeout=30)
                    if run.returncode or run.stderr or report.read_text().splitlines() != expected:
                        raise ValueError((command, bits, history, run.stderr, expected))
                    samples.append([str(output), 1])
    execute(samples)
    return len(samples)


def strict_undefined_survey(work, commands):
    count = 0
    samples = []
    for bits in (32, 64):
        caller = compile_object(work, bits, "caller", "int a(void); int run(void){return a();}")
        original = compile_object(work, bits, "original", "int a(void){return 9;}")
        wa = compile_object(work, bits, "wrap_a", "int d(void); int __wrap_a(void){return d()+10;}")
        wd = compile_object(work, bits, "wrap_d", "int __wrap_d(void){return 3;}")
        subprocess.run(["llvm-ar", "rcs", "strict.a", wd, wa], cwd=work, check=True)
        for history in [("a", "d"), ("d", "a", "d")]:
            for command in commands:
                count += 1
                output = work / f"strict-{count}.wasm"
                output.write_bytes(b"older output")
                run = subprocess.run([*command, f"-mwasm{bits}", "--no-entry", "--export=run", *spell(history),
                                      caller, original, "strict.a", "-o", output], cwd=work,
                                     text=True, capture_output=True, timeout=30)
                if history[0] == "a":
                    if run.returncode or run.stderr:
                        raise ValueError((command, history, run.stderr))
                    samples.append([str(output), 13])
                else:
                    lines = run.stderr.splitlines()
                    if (run.returncode != 1 or len(lines) != 1
                            or not lines[0].endswith(": strict.a(wrap_a.o): undefined symbol: d")
                            or output.read_bytes() != b"older output"):
                        raise ValueError((command, history, run.returncode, lines))
    execute(samples)
    return count, len(samples)


def bitcode_survey(work, commands, adapter):
    links = 0
    samples = []
    for bits, mode in product((32, 64), ("full", "thin")):
        flag = "-flto=" + mode
        original = compile_object(work, bits, "original", "int a(int x){return 11+x;}", flag)
        caller = compile_object(work, bits, "caller", "int a(int); int run(void){return a(6);}", flag)
        wrap = compile_object(work, bits, "wrap", "int __real_a(int); int __wrap_a(int x){return __real_a(x)+50;}", flag)
        for i, command in enumerate(commands):
            args = [*command, f"-mwasm{bits}"]
            if i and adapter:
                args.append("--lto-adapter=" + str(adapter))
            for wrapped in (False, True):
                flags = ["--wrap=absent", "-wrap", "a"] if wrapped else ["--wrap=absent"]
                for partial in (False, True):
                    inputs = [caller, original, wrap] if wrapped else [caller, original]
                    if partial:
                        result = subprocess.run([*args, "-r", *flags, *inputs, "-o", "partial.o"], cwd=work,
                                                text=True, capture_output=True, timeout=90)
                        if result.returncode or result.stderr:
                            raise ValueError((args, mode, flags, result.stderr))
                        links += 1
                        inputs = ["partial.o"]
                    output = work / f"bitcode-{links}.wasm"
                    run = subprocess.run([*args, "--no-entry", "--export=run", *([] if partial else flags),
                                          *inputs, "-o", output], cwd=work, text=True, capture_output=True, timeout=90)
                    if run.returncode or run.stderr:
                        raise ValueError((args, mode, flags, partial, run.stderr))
                    links += 1
                    samples.append([str(output), 67 if wrapped else 17])
    execute(samples)
    return links, len(samples)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    parser.add_argument("--lto-adapter", type=Path)
    args = parser.parse_args()
    bald = args.linker.resolve(strict=True)
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        named = work / ("wasm-ld" + EXE)
        if EXE:
            shutil.copy2(bald, named)
        else:
            named.symlink_to(bald)
        commands = [[reference_lld("wasm-ld")], [named, "--no-fork"], [bald, "--no-fork"]]
        native = archive_order_survey(work, commands)
        aliases = synthetic_alias_survey(work, commands)
        strict, strict_ran = strict_undefined_survey(work, commands)
        links, ran = bitcode_survey(work, commands, args.lto_adapter.resolve(strict=True) if args.lto_adapter else None)
    print(f"Checked {native} archive, {aliases} synthetic alias, {strict} strict and {links} bitcode links. "
          f"Executed {native + aliases + strict_ran + ran} modules.")
