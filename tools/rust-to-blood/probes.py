#!/usr/bin/env python3
"""Compare many small Rust functions with their translation.

    probes.py [--seeds FROM-TO] [--tool FILE] [NAME...]

A name is a file in probes/: a `.rs` file holds fixed functions, a `.py` file
prints random ones for a seed. Each `pub fn c_*() -> String` is run in Rust and
must give the same text, or panic too, in Blood. What the translator refuses or
Blood rejects is counted, not compared. The exit code is 1 if a result differs.
"""
import argparse
import collections
import re
import subprocess
import sys
import tempfile
from pathlib import Path

from check import ENV, HERE, blood, run, rust_binaries

RUSTC = ["rustc", "--edition=2024", "-Awarnings", "-Aunconditional_panic", "-Aarithmetic_overflow"]
# Forms of random functions that may be left out when rustc rejects them.
OWN = re.compile(r"(?:pub )?(?:impl Q \{ )?fn (?:c_[a-z]?|[fu])(\d+)\b")


def compiled(source, root, libraries):
    """The source without the random functions that rustc rejects, and its program."""
    file, lines = root / "main.rs", source.split("\n")
    for _ in range(40):
        text = "\n".join(lines)
        arms = "".join(f'"{c}" => print!("{{}}", {c}()),' for c in cases_of(text))
        file.write_text(f"{text}\nfn main() {{ match std::env::args().nth(1).unwrap().as_str() {{ {arms} _ => {{}} }} }}")
        done = run([*RUSTC, "-O", "-Coverflow-checks=off", "--error-format=short", *libraries, "-o", root / "main", file], env=ENV)
        if not done.returncode:
            return text, root / "main"
        bad = {OWN.match(lines[int(n) - 1]) for n in re.findall(r"main\.rs:(\d+):\d+: error", done.stderr)}
        if not bad or None in bad:
            break
        numbers = {m[1] for m in bad}
        lines = [line for line in lines if not ((m := OWN.match(line)) and m[1] in numbers)]
    sys.exit(done.stderr[:3000])


def cases_of(text):
    return re.findall(r"^pub fn (c_\w+)\(\)", text, re.M)


def quoted(text):
    return '"' + text.replace("\\", "\\\\").replace('"', '\\"') + '"'


def rejected(output, text):
    """The cases that need a function in which Blood found an error."""
    lines, named, uses = text.split("\n"), None, collections.defaultdict(set)
    owner = []
    for line in lines:
        if found := re.match(r"(?:pub )?fn ([\w.]+)", line):
            named = found[1]
        elif named:
            for callee in re.findall(r"([\w.]+)[(<]", line):
                uses[callee].add(named)
        owner.append(named)
    todo = {owner[int(n) - 1] for n in re.findall(r"src/lib\.blood:(\d+)", output)} - {None}
    seen = set()
    while todo:
        name = todo.pop()
        seen.add(name)
        todo |= uses[name] - seen
    return {name for name in seen if name.startswith("c_")}


def compare(source, tool, root, libraries, merged):
    text, program = compiled(source, root, libraries)
    wanted = {}
    for case in cases_of(text):
        done = run([program, case], 5)
        if done.returncode != 124:
            wanted[case] = None if done.returncode else done.stdout
    out, crate, bad, reasons = root / "out", root / "probe", set(), collections.Counter()
    (crate / "src").mkdir(parents=True)
    (crate / "Cargo.toml").write_text('[package]\nname = "probe"\nversion = "0.1.0"\nedition = "2024"\n')
    while True:
        kept = [line for line in text.split("\n") if not ((m := re.match(r"pub fn (c_\w+)\(\)", line)) and (m[1] in bad or m[1] not in wanted))]
        tests = "".join(
            f"#[test] fn t{case}() {{ " + (f"{case}();" if value is None else f"assert_eq!({case}(), {quoted(value)});") + " }\n"
            for case, value in wanted.items() if case not in bad
        )
        (crate / "src/lib.rs").write_text("\n".join(kept) + f"\n#[cfg(test)]\nmod tests {{\nuse super::*;\n{tests}}}\n")
        done = run([tool, crate, out, *merged], env=ENV)
        if not (out / "tests.tsv").exists():
            sys.exit(done.stderr[-3000:])
        refused = re.findall(r"unsupported: (.*)", done.stdout + done.stderr)
        built = blood(["build", "probe.main", "--release", "-o", "program"], out)
        if not built.returncode:
            break
        output = built.stdout + built.stderr
        new = rejected(output, (out / "src/lib.blood").read_text()) - bad
        if not new:
            sys.exit(f"Blood rejects code that no case needs:\n{output[:3000]}")
        bad |= new
        reasons.update(line[:150] for line in output.splitlines() if line.startswith("["))
    wrong, ran = [], 0
    for line in (out / "tests.tsv").read_text().splitlines():
        name, state = line.split("\t")[:2]
        if state != "run":
            continue
        case, ran = name.split("::")[-1][1:], ran + 1
        done = run([out / "program", name], 60, cwd=out)
        if (done.returncode == 0) != (wanted[case] is not None):
            said = (re.findall(r"^ *left: (.*)", done.stderr, re.M) or [done.stderr.strip()[-200:] or "no error"])[-1]
            names = f"pub fn {case}()", f"fn u{case[3:]}("
            wrong.append((case, wanted[case], said, "\n    ".join(l for l in text.split("\n") if l.startswith(names))))
    return len(wanted), len(bad), ran, wrong, collections.Counter(refused), reasons


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--seeds", default="1-3", help="for the random functions, such as 7 or 1-20")
    parser.add_argument("--tool", type=Path, help="a translator that is built already")
    parser.add_argument("--reasons", action="store_true", help="also count why functions are refused or rejected")
    parser.add_argument("names", nargs="*")
    options = parser.parse_args()
    first, _, last = options.seeds.partition("-")
    seeds = range(int(first), int(last or first) + 1)
    if options.tool is None:
        done = run(["cargo", "build", "--release"], 1200, cwd=HERE, env=ENV)
        if done.returncode:
            sys.exit(done.stderr)
        options.tool = HERE / "target/release/rust-to-blood"
    differ, why = False, collections.Counter()
    for file in sorted((HERE / "probes").iterdir()):
        if options.names and file.stem not in options.names:
            continue
        libraries = merged = ()
        if file.stem == "arena":
            # A crate that depends on nothing but the storage.
            _, tool, rust = rust_binaries(["bald-merge-radix"])
            libraries, merged = rust["bald-merge-radix"][0], tool["bald-merge-radix"]
        if file.stem == "parallel":
            wanted = [a for a in rust_binaries(["bald-par"])[1]["bald-par"] if a.startswith(("rayon=", "dependency="))]
            libraries = merged = [x for a in wanted for x in ("-L" if a[0] == "d" else "--extern", a)]
        for seed in seeds if file.suffix == ".py" else [None]:
            source = file.read_text() if seed is None else subprocess.check_output([sys.executable, file, str(seed)], text=True)
            with tempfile.TemporaryDirectory() as root:
                count, bad, ran, wrong, refused, reasons = compare(source, options.tool.resolve(), Path(root), libraries, merged)
            why.update(refused + reasons)
            label = file.stem if seed is None else f"{file.stem} {seed}"
            print(f"{label}: {count} cases, {ran} ran, {bad} rejected by Blood, {len(wrong)} wrong", flush=True)
            for case, value, said, line in wrong:
                differ = True
                print(f"  {case}: Rust gives {'a panic' if value is None else repr(value)}, Blood {said}\n    {line}")
    if options.reasons:
        for reason, count in why.most_common(40):
            print(f"{count:5} {reason[:200]}")
    sys.exit(differ)


if __name__ == "__main__":
    main()
