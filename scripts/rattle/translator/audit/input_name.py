#!/usr/bin/env python3
"""Run Bald's real Rust tests with the staged library and experimental static."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def wrap():
    # Cargo compiles against a private target directory. Exchange only the two
    # exact crate roots, leaving compiler flags and every SIMD body intact.
    compiler, *args = sys.argv[1:]
    root = Path(os.environ["BALD_STATIC_AUDIT"])
    for key, (original, alternate) in json.loads((root / "paths.json").read_text()).items():
        for i, arg in enumerate(args):
            if arg.endswith(".rs") and Path(arg).resolve() == Path(original):
                args[i] = alternate
                (root / key).touch()
    os.execvp(compiler, [compiler, *args])


def run(before, after):
    from dispatch import ROOT, TARGET, typed

    repo = ROOT.parents[2]
    source = repo / "crates/bald-input-name/src/lib.rs"
    with tempfile.TemporaryDirectory() as scratch:
        root = Path(scratch)
        alternate = typed(source, root / "lib.rs", "NUL_LEN_IMPL", "NulLenFn", "nul_len_resolve")
        replacements = {"library": [str(before), str(after)], "client": [str(source), str(alternate)]}
        (root / "paths.json").write_text(json.dumps(replacements))
        env = dict(os.environ, RUSTC_WRAPPER=str(Path(__file__).resolve()), BALD_STATIC_AUDIT=scratch,
                   CARGO_INCREMENTAL="0")
        subprocess.run(["cargo", "test", "--locked", "--lib", "-p", "bald-input-name",
                        "--target", TARGET, "--target-dir", root / "target", "-j2"],
                       cwd=repo, env=env, check=True)
        for key in replacements:
            if not (root / key).exists():
                raise RuntimeError(f"Cargo did not compile the replacement {key}")


if __name__ == "__main__":
    if "BALD_STATIC_AUDIT" in os.environ:
        wrap()
    from dispatch import sources
    run(*sources())
