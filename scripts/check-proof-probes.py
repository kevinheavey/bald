#!/usr/bin/env python3
"""Type-check the Rust programs in verification/ that proof tests compile against Bald's crates.

They belong to no Cargo package, so Clippy does not see them, and a new field or argument in a crate
breaks them only in CI. This reads the metadata that `cargo clippy --release --workspace --all-targets`
leaves behind, which check-before-commit.sh has just run, and links nothing.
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
CLIPPY = ["cargo", "clippy", "--release", "--workspace", "--all-targets", "--message-format=json"]


def libraries():
    """The metadata of each library that Clippy checked, and the folders with their dependencies."""
    run = subprocess.run(CLIPPY, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    if run.returncode:
        sys.exit(f"{run.stderr}\nproof-probes: Clippy failed")
    found, folders = {}, set()
    for event in map(json.loads, run.stdout.splitlines()):
        if event["reason"] != "compiler-artifact" or event["profile"]["test"]:
            continue
        for path in event["filenames"]:
            folders.add(Path(path).parent)
            # A build script can need its own copy of a crate, without optimization.
            if path.endswith(".rmeta") and {"lib", "rlib"} & {*event["target"]["kind"]}:
                name, level = event["target"]["name"].replace("-", "_"), event["profile"]["opt_level"]
                found[name] = max(found.get(name, ("", "")), (level, path))
    return {name: path for name, (_, path) in found.items()}, sorted(folders)


def main():
    known, folders = libraries()
    # The scripts complete some of the other files before they compile them.
    home = ROOT / "verification"
    probes = sorted({home / name for script in home.glob("*.py")
                     for name in re.findall(r'build_probe\([^",]*"(\w+\.rs)"', script.read_text())
                     if (home / name).exists()})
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
