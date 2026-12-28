#!/usr/bin/env python3
"""Translate crates, build them with Blood and compare every test with Rust.

    check.py [--json FILE] CRATE...

A crate passes when it translates without a refusal, Blood builds it, both
sides have the same tests, and every test has the same outcome. Each Blood
test runs in a process of its own. Nothing here is taken as equal because it
could not be run.
"""
import argparse
import concurrent.futures
import json
import os
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
BALD = HERE.parent.parent
OUT = HERE / "out"
BLOOD = "0.0.25"


def run(command, seconds=600, **kwargs):
    try:
        return subprocess.run(command, capture_output=True, text=True, errors="replace", timeout=seconds, **kwargs)
    except subprocess.TimeoutExpired:
        return subprocess.CompletedProcess(command, 124, "", f"stopped after {seconds} seconds")


def tool_environment():
    env = dict(os.environ, RUSTC_BOOTSTRAP="1")
    env["PATH"] = f"{Path.home()}/.blood/bin:{env['PATH']}"
    root = run(["rustc", "--print", "sysroot"], cwd=HERE).stdout.strip()
    env["LD_LIBRARY_PATH"] = f"{root}/lib"
    return env


ENV = tool_environment()


def rust_binaries(crates):
    """Build the Rust tests of all crates; paths of the test programs by crate."""
    command = ["cargo", "test", "--profile", "ci-test", "--no-run", "--lib", "--tests", "--message-format=json", "--no-fail-fast"]
    done = run(command + [f"-p={c}" for c in crates], 3600, cwd=BALD)
    if done.returncode:
        sys.exit(done.stderr[-4000:])
    found = {}
    for line in done.stdout.splitlines():
        message = json.loads(line)
        if message.get("executable") and message.get("profile", {}).get("test"):
            crate = Path(message["manifest_path"]).parent.name
            kind = message["target"]["kind"]
            stem = message["target"]["name"].replace("-", "_")
            found.setdefault(crate, []).append(("" if "test" not in kind else f"it_{stem}::", message["executable"]))
    return found


def rust_outcomes(crate, binaries):
    outcomes = {}
    for prefix, binary in binaries:
        done = run([binary, "--test-threads=2"], cwd=BALD / "crates" / crate)
        for name, result in re.findall(r"^test (\S+)(?: - should panic)? \.\.\. (ok|FAILED|ignored)", done.stdout, re.M):
            outcomes[prefix + name] = result
    return outcomes


def panic_text(stderr):
    """Blood's traps in Rust's words, for `should_panic(expected)`."""
    text = re.sub(r"index (\d+) out of bounds for len (\d+)", r"index out of bounds: the len is \2 but the index is \1", stderr)
    return text.replace("division by zero", "attempt to divide by zero")


def blood_outcome(program, name, expected, directory):
    done = run([program, name], 120, cwd=directory)
    if expected == "-":
        return ("ok", "") if done.returncode == 0 else ("FAILED", done.stderr[-600:] or f"exit {done.returncode}")
    wanted = expected.removeprefix("panic:")
    if done.returncode in (1, 101) and wanted in panic_text(done.stderr) and "that Rust never reaches" not in done.stderr:
        return "ok", ""
    return "FAILED", f"wanted a panic with {wanted!r}, got exit {done.returncode}: {done.stderr[-600:]}"


def check(crate, binaries):
    source, out = BALD / "crates" / crate, OUT / crate
    out.mkdir(parents=True, exist_ok=True)
    result = {"crate": crate, "tests": 0, "agree": 0, "stage": "translate", "detail": ""}
    done = run([HERE / "target/release/rust-to-blood", source, out], env=ENV)
    if done.returncode:
        result["detail"] = done.stderr[-6000:]
        return result
    result["lines"] = len((out / "src/lib.blood").read_text().splitlines())
    result["stage"] = "build"
    package = crate.replace("-", "_")
    program = out / "program"
    program.unlink(missing_ok=True)
    done = run(["blood", "build", f"{package}.main", "--release", "-o", program], env=ENV, cwd=out)
    if done.returncode or not program.exists():
        result["detail"] = (done.stdout + done.stderr)[:6000]
        return result
    result["stage"] = "test"
    rust = rust_outcomes(crate, binaries)
    listed = [line.split("\t") for line in (out / "tests.tsv").read_text().splitlines()]
    result["tests"] = len(rust)
    problems = []
    if {name for name, *_ in listed} != set(rust):
        problems.append(f"different tests: {sorted({n for n, *_ in listed} ^ set(rust))}")
    for name, state, expected in listed:
        mine, why = ("ignored", "") if state == "ignored" else blood_outcome(program, name, expected, source)
        if mine == rust.get(name):
            result["agree"] += 1
        else:
            problems.append(f"{name}: Rust {rust.get(name)}, Blood {mine}: {why}")
    result["detail"] = "\n".join(problems)
    if not problems:
        result["stage"] = "pass"
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--json", type=Path)
    parser.add_argument("crates", nargs="+")
    args = parser.parse_args()
    version = run(["blood", "--version"], env=ENV).stdout
    if BLOOD not in version:
        sys.exit(f"Blood {BLOOD} is needed, found {version!r}")
    built = run(["cargo", "build", "--release"], 1200, cwd=HERE)
    if built.returncode:
        sys.exit(built.stderr)
    binaries = rust_binaries(args.crates)
    with concurrent.futures.ThreadPoolExecutor(max(1, (os.cpu_count() or 2) - 1)) as pool:
        results = list(pool.map(lambda c: check(c, binaries.get(c, [])), args.crates))
    for r in results:
        print(f"{r['stage']:9} {r['agree']:3}/{r['tests']:<3} {r['crate']}")
        if r["stage"] != "pass":
            print("    " + r["detail"][:1500].replace("\n", "\n    "))
    passed = [r for r in results if r["stage"] == "pass"]
    tests = sum(r["tests"] for r in passed)
    print(f"{len(passed)} of {len(results)} crates pass; their {tests} tests agree")
    if args.json:
        args.json.write_text(json.dumps(results, indent=1) + "\n")
    sys.exit(len(passed) != len(results))


if __name__ == "__main__":
    main()
