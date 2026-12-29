#!/usr/bin/env python3
"""Change crates at random and compare what their tests say in both languages.

    mutants.py [--count N] [--seed N] CRATE...

Each mutant changes one operator or number of the Rust source. Its tests may
pass or fail, but Rust and Blood must agree on every one. This finds wrong
translations that the unchanged crates' tests do not reach. Of a crate that
check.py calls partial, it compares the tests that are not refused.
"""
import argparse
import concurrent.futures
import os
import random
import re
import resource
import shutil
import sys
import tempfile
from pathlib import Path

from check import BALD, ENV, HERE, blood_outcome, run, rust_binaries

SWAPS = {
    " < ": [" <= ", " > "], " <= ": [" < "], " > ": [" >= ", " < "], " >= ": [" > "], " == ": [" != "],
    " != ": [" == "], " + ": [" - "], " - ": [" + "], " * ": [" + "], " / ": [" * "], " % ": [" / "],
    " && ": [" || "], " || ": [" && "], " & ": [" | "], " | ": [" & "], " ^ ": [" | "], " << ": [" >> "],
    " >> ": [" << "], "wrapping_add": ["wrapping_sub"], "saturating_sub": ["wrapping_sub"], ".min(": [".max("],
    ".max(": [".min("], "true": ["false"], "false": ["true"], "..=": [".."], ".rev()": [""], ".skip(1)": [""],
    ".is_some()": [".is_none()"], ".is_none()": [".is_some()"], ".any(": [".all("], ".all(": [".any("],
    "continue;": ["break;"], "break;": ["continue;"],
}
PLACES = re.compile("|".join(re.escape(s) for s in sorted(SWAPS, key=len, reverse=True)) + r"|(?<![\w.'\"#])\d+(?![\w.'\"])")


def limits():
    # A mutant may ask for all memory.
    resource.setrlimit(resource.RLIMIT_AS, (4 << 30, 4 << 30))


def places(crate):
    """Every spot of the crate's own code that a mutant can change."""
    found = []
    for path in sorted((BALD / "crates" / crate / "src").rglob("*.rs")):
        text = path.read_text()
        for match in PLACES.finditer(text):
            line = text[text.rfind("\n", 0, match.start()) + 1 : match.start()]
            if "//" in line or "#[" in line or "|" in match.group() and " | " == match.group() and "=>" in text[match.end() :].split("\n")[0]:
                continue
            found.append((path.relative_to(BALD / "crates" / crate), match.start(), match.group()))
    return found


def mutate(rng, crate, spots):
    path, at, old = rng.choice(spots)
    new = str(int(old) + 1) if old.isdigit() else rng.choice(SWAPS[old])
    return crate, path, at, old, new


def verdicts(root, done_codes=(0, 3, 4), rust=(), tool=(), env=ENV):
    """Test the crate in `root` in both languages: what happened, and why.

    `rust` and `tool` are more arguments for rustc and for the translator, `env` is rustc's.
    """
    name = root.name.replace("-", "_")
    flags = ["--edition=2024", "-Copt-level=1", "-Coverflow-checks=off", "-Cdebug-assertions=off", "-Awarnings"]
    library = root / f"lib{name}.rlib"
    # What each program puts before its tests' names, and how it is compiled.
    programs = {"": ["--test", f"--crate-name={name}", root / "src/lib.rs", "-o", root / "rust"]}
    builds = [programs[""]]
    if tests := sorted((root / "tests").glob("*.rs")):
        builds.append(["--crate-type=rlib", f"--crate-name={name}", root / "src/lib.rs", "-o", library])
    for test in tests:
        stem = test.stem.replace("-", "_")
        programs[f"it_{stem}::"] = ["--test", f"--crate-name={stem}", "--extern", f"{name}={library}", test, "-o", root / f"rust_{stem}"]
        builds.append(programs[f"it_{stem}::"])
    for build in builds:
        done = run(["rustc", *flags, *build, *rust], env=env, cwd=HERE)
        if done.returncode:
            return "invalid", done.stderr[:300]
    out = root / "out"
    done = run([HERE / "target/release/rust-to-blood", root, out, *tool], env=ENV)
    if done.returncode not in done_codes:
        return "refused", f"exit {done.returncode}: {done.stderr[-300:]}"
    done = run(["blood", "build", f"{name}.main", "--release", "--symbols", "-o", out / "program"], env=ENV, cwd=out)
    if done.returncode:
        return "refused", (done.stdout + done.stderr)[:300]
    outcomes = {}
    for prefix, build in programs.items():
        done = run([build[-1], "--test-threads=1"], 10, cwd=root, preexec_fn=limits)
        if done.returncode not in (0, 101):
            return "stopped", f"Rust ended with {done.returncode}"
        found = re.findall(r"^test (\S+)(?: - should panic)? \.\.\. (ok|FAILED)", done.stdout, re.M)
        outcomes |= {prefix + test: outcome for test, outcome in found}
    problems, failed = [], False
    for line in (out / "tests.tsv").read_text().splitlines():
        test, state, expected = line.split("\t")
        if state != "run" or test not in outcomes:
            continue
        mine, why = blood_outcome(out / "program", test, expected, root)
        failed |= outcomes[test] == "FAILED"
        if mine != outcomes[test]:
            problems.append(f"{test}: Rust {outcomes[test]}, Blood {mine} {why}")
    if problems:
        return "DIFFERS", "\n".join(problems)
    return "both fail" if failed else "both pass", ""


def compare(mutant, tool, rust):
    crate, path, at, old, new = mutant
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory) / crate
        # Tests can include files of the crates beside theirs.
        for other in (BALD / "crates").iterdir():
            (Path(directory) / other.name).symlink_to(other)
        root.unlink()
        shutil.copytree(BALD / "crates" / crate, root)
        text = (root / path).read_text()
        (root / path).write_text(text[:at] + new + text[at + len(old) :])
        where = f"{crate}/{path}:{text.count(chr(10), 0, at) + 1}: {old.strip()!r} to {new.strip()!r}"
        given, env = rust[crate]
        verdict, why = verdicts(root, (0, 1, 3, 4), given, tool[crate], ENV | env)
        return verdict, where, why


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--count", type=int, default=100)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("crates", nargs="+")
    args = parser.parse_args()
    rng = random.Random(args.seed)
    spots = {c: s for c in args.crates if (s := places(c))}
    mutants = [mutate(rng, c, spots[c]) for c in (rng.choice(sorted(spots)) for _ in range(args.count))]
    _, tool, rust = rust_binaries(args.crates)
    counts = {}
    with concurrent.futures.ThreadPoolExecutor(max(1, (os.cpu_count() or 2) - 1)) as pool:
        for verdict, where, why in pool.map(lambda m: compare(m, tool, rust), mutants):
            counts[verdict] = counts.get(verdict, 0) + 1
            if verdict in ("DIFFERS", "stopped", "refused"):
                print(f"{verdict}: {where}\n    " + why.replace("\n", "\n    "), flush=True)
    print(", ".join(f"{n} {verdict}" for verdict, n in sorted(counts.items())))
    sys.exit("DIFFERS" in counts)


if __name__ == "__main__":
    main()
