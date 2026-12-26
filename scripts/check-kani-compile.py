#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Type check the Kani proofs without Kani.

Nothing else before the nightly proofs compiles `cfg(kani)` code, so a
changed signature could disable a crate's proofs and those of the crates
that use it. This checks the crates that contain proofs, with their tests,
as `cargo check` with `--cfg kani` and the small stand-in for Kani's library
in scripts/kani-stub/. If a proof needs more of the library, add it there.

A stub must have the type of the function it replaces. List functions that
the proof cannot name, being private, as PRIVATE in kani_macros.rs. The solver never runs,
and errors that only Kani's own compiler reports are not found.

The external crates' metadata comes from an earlier clippy or check with the
same profile, if there was one.

Usage: scripts/check-kani-compile.py [--profile PROFILE] [CRATE...]
"""

import argparse
import hashlib
import json
import os
import shlex
import subprocess
import sys
from pathlib import Path

from kani import ROOT, crates_with_proofs

STUB = ROOT / "scripts/kani-stub"
WRAPPER = """#!/bin/sh
exec "$@" --cfg kani --extern kani={library} -L dependency={directory}
"""


def cargo_target() -> Path:
    metadata = subprocess.check_output(["cargo", "metadata", "--offline", "--no-deps", "--format-version", "1"], cwd=ROOT)
    return Path(json.loads(metadata)["target_directory"])


def build_stub(target: Path) -> Path:
    """Compile the stand-in unless it is current, and return a rustc wrapper that offers it."""
    sources = [STUB / "kani_macros.rs", STUB / "kani.rs"]
    version = subprocess.check_output(["rustc", "-vV"], cwd=ROOT)
    parts = [WRAPPER.encode(), version, *(source.read_bytes() for source in sources)]
    # Cargo notices a wrapper at another path, not a change of the library behind it.
    directory = target / "kani-stub" / hashlib.sha256(b"\0".join(parts)).hexdigest()[:16]
    wrapper = directory / "rustc-kani"
    if not wrapper.is_file():
        directory.mkdir(parents=True, exist_ok=True)
        for source, kind in zip(sources, ("proc-macro", "rlib"), strict=True):
            macros = [] if kind == "proc-macro" else ["--extern", "kani_macros"]
            subprocess.run(["rustc", "--edition", "2024", "--crate-type", kind, "--out-dir", directory,
                            "-L", directory, *macros, source], cwd=ROOT, check=True)
        partial = directory / f"rustc-kani.{os.getpid()}"
        partial.write_text(WRAPPER.format(library=shlex.quote(str(directory / "libkani.rlib")),
                                          directory=shlex.quote(str(directory))))
        partial.chmod(0o755)
        partial.replace(wrapper)
    return wrapper


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--profile", default="release", help="cargo profile, release by default")
    parser.add_argument("crates", nargs="*", help="check only these crates")
    args = parser.parse_args()
    crates = args.crates or crates_with_proofs()
    # With no -p arguments Cargo would silently select the entire workspace.
    if not crates:
        print("kani-compile: OK (0 crates)")
        return 0
    env = dict(os.environ, RUSTC_WORKSPACE_WRAPPER=str(build_stub(cargo_target())))
    command = ["cargo", "check", "--profile", args.profile, "--lib", "--tests", "--quiet", "--keep-going"]
    for crate in crates:
        command += ["-p", crate]
    if subprocess.run(command, cwd=ROOT, env=env).returncode:
        print("kani-compile: these Kani proofs do not compile; see scripts/check-kani-compile.py", file=sys.stderr)
        return 1
    print(f"kani-compile: OK ({len(crates)} crates)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
