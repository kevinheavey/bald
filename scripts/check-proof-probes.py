#!/usr/bin/env python3
"""Type-check the Rust programs in verification/ that proof tests compile against Bald's crates.

    scripts/check-proof-probes.py [PROGRAM.rs...]
    scripts/check-proof-probes.py --release-check

They belong to no Cargo package, so Clippy does not see them, and a new field or argument in a crate
breaks them only in CI. This reads the metadata that `cargo clippy --release --workspace --all-targets`
leaves behind and links nothing. --release-check locks dependencies and refuses warnings. With names of programs, it
runs Clippy only for the crates that these name. changed-proofs.py lists the ones that a change can break.
"""

from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CLIPPY = ["cargo", "clippy", "--release", "--message-format=json"]


def programs():
    """Each program, with the crates of the workspace that it names."""
    home = ROOT / "verification"
    # The scripts complete some of the other files before they compile them.
    found = sorted({home / name for script in home.glob("*.py")
                    for name in re.findall(r'build_probe\([^",]*"(\w+\.rs)"', script.read_text())
                    if (home / name).exists()})
    crates = {path.parent.name for path in (ROOT / "crates").glob("*/Cargo.toml")}
    return {path: {name.replace("_", "-") for name in re.findall(r"\bbald\w*", path.read_text())} & crates for path in found}


def libraries(what, strict=False):
    """The metadata of each library that Clippy checked, and the folders with their dependencies."""
    run = subprocess.run([*CLIPPY, *what], cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    # Cargo emits its own diagnostics on stderr and compiler diagnostics as
    # JSON on stdout, including warnings replayed from cached artifacts.
    diagnostics = {}
    if strict:
        lines = run.stderr.splitlines()
        for index, line in enumerate(lines):
            if line.startswith(("warning", "error")):
                diagnostics["\n".join(lines[index:index + 9])] = None
    found, folders = {}, set()
    for line in run.stdout.splitlines():
        try:
            event = json.loads(line)
        except json.JSONDecodeError:
            sys.exit(f"{run.stderr}\nproof-probes: unexpected Clippy output: {line}")
        if event["reason"] == "compiler-message":
            message = event["message"]
            if message["level"] == "error" or (strict and message["level"] == "warning"):
                diagnostics[message.get("rendered") or message["message"]] = None
        if event["reason"] != "compiler-artifact" or event["profile"]["test"]:
            continue
        for path in event["filenames"]:
            folders.add(Path(path).parent)
            # A build script can need its own copy of a crate, without optimization.
            if path.endswith(".rmeta") and {"lib", "rlib"} & {*event["target"]["kind"]}:
                name, level = event["target"]["name"].replace("-", "_"), event["profile"]["opt_level"]
                found[name] = max(found.get(name, ("", "")), (level, path))
    if run.returncode or diagnostics:
        # Avoid dumping progress for thousands of crates on failure.
        details = "\n".join(diagnostics) if diagnostics else run.stderr
        sys.exit("\n".join(details.splitlines()[:80]) + "\nproof-probes: Clippy failed")
    return {name: path for name, (_, path) in found.items()}, sorted(folders)


def main():
    probes = programs()
    strict = sys.argv[1:] == ["--release-check"]
    if not strict and (names := set(sys.argv[1:])):
        if unknown := names - {path.name for path in probes}:
            sys.exit(f"proof-probes: no such program: {' '.join(sorted(unknown))}")
        probes = {path: crates for path, crates in probes.items() if path.name in names}
        what = [part for crate in sorted(set().union(*probes.values())) for part in ("-p", crate)]
    else:
        what = ["--workspace", "--all-targets"]
    if strict:
        what.append("--locked")
    known, folders = libraries(what, strict)
    if strict:
        print("check-release: check-proof-probes", flush=True)
    with tempfile.TemporaryDirectory() as out, ThreadPoolExecutor(max_workers=os.cpu_count()) as pool:
        def check(path):
            return subprocess.run(
                ["rustc", "--edition=2024", "--emit=metadata", "--cap-lints=allow", "--out-dir", out, path,
                 *(f"-Ldependency={folder}" for folder in folders),
                 *(part for name, library in known.items() for part in ("--extern", f"{name}={library}"))],
                cwd=ROOT, stderr=subprocess.PIPE, text=True)
        failed = [(path, run.stderr) for path, run in zip(probes, pool.map(check, probes)) if run.returncode]
    for path, errors in failed:
        print(f"{path.relative_to(ROOT)}:\n{errors}", file=sys.stderr)
    if failed or not probes:
        sys.exit(f"proof-probes: {len(failed)} of {len(probes)} programs do not compile")
    print(f"proof-probes: OK ({len(probes)} programs)")


if __name__ == "__main__":
    main()
