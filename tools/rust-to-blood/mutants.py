#!/usr/bin/env python3
"""Change crates at random and compare what their unit tests say in both languages.

    mutants.py [--count N] [--seed N] CRATE...

Each mutant changes one operator or number of the Rust source. Its tests may
pass or fail, but Rust and Blood must agree on every one. This finds wrong
translations that the unchanged crates' tests do not reach. Use it on crates
that pass check.py.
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


def verdicts(root, done_codes=(0, 3, 4), rust=(), tool=()):
    """Test the crate in `root` in both languages: what happened, and why.

    `rust` and `tool` are more arguments for rustc and for the translator.
    """
    name = root.name.replace("-", "_")
    flags = ["--edition=2024", "-Copt-level=1", "-Coverflow-checks=off", "-Cdebug-assertions=off", "-Awarnings"]
    done = run(["rustc", "--test", *flags, f"--crate-name={name}", root / "src/lib.rs", "-o", root / "rust", *rust], env=ENV, cwd=HERE)
    if done.returncode:
        return "invalid", done.stderr[:300]
    out = root / "out"
    done = run([HERE / "target/release/rust-to-blood", root, out, *tool], env=ENV)
    if done.returncode not in done_codes:
        return "refused", f"exit {done.returncode}: {done.stderr[-300:]}"
    done = run(["blood", "build", f"{name}.main", "--release", "-o", out / "program"], env=ENV, cwd=out)
    if done.returncode:
        return "refused", (done.stdout + done.stderr)[:300]
    done = run([root / "rust", "--test-threads=1"], 10, cwd=root, preexec_fn=limits)
    outcomes = dict(re.findall(r"^test (\S+)(?: - should panic)? \.\.\. (ok|FAILED)", done.stdout, re.M))
    if done.returncode not in (0, 101):
        return "stopped", f"Rust ended with {done.returncode}"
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


def packages(arguments):
    """What of a crate's arguments names packages that aren't Bald's."""
    pairs = zip(arguments, arguments[1:])
    return [a for flag, value in pairs if flag in ("--extern", "-L") for a in (flag, value)]


def compare(mutant, libraries):
    crate, path, at, old, new = mutant
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory) / crate
        shutil.copytree(BALD / "crates" / crate, root)
        text = (root / path).read_text()
        (root / path).write_text(text[:at] + new + text[at + len(old) :])
        where = f"{crate}/{path}:{text.count(chr(10), 0, at) + 1}: {old.strip()!r} to {new.strip()!r}"
        verdict, why = verdicts(root, rust=libraries[crate], tool=libraries[crate])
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
    libraries = {crate: packages(given) for crate, given in rust_binaries(args.crates)[1].items()}
    counts = {}
    with concurrent.futures.ThreadPoolExecutor(max(1, (os.cpu_count() or 2) - 1)) as pool:
        for verdict, where, why in pool.map(lambda m: compare(m, libraries), mutants):
            counts[verdict] = counts.get(verdict, 0) + 1
            if verdict in ("DIFFERS", "stopped", "refused"):
                print(f"{verdict}: {where}\n    " + why.replace("\n", "\n    "), flush=True)
    print(", ".join(f"{n} {verdict}" for verdict, n in sorted(counts.items())))
    sys.exit("DIFFERS" in counts)


if __name__ == "__main__":
    main()
