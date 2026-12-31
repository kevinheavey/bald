#!/usr/bin/env python3
"""Substitute only the private diagnostic main, preserving Cargo's release command."""
import os
from pathlib import Path
import sys

compiler, *arguments = sys.argv[1:]
if (arguments[:2] == ["--crate-name", "bald"] and "--crate-type" in arguments
        and arguments[arguments.index("--crate-type") + 1] == "bin"):
    index = arguments.index("crates/bald/src/main.rs")
    if (Path(arguments[index]).resolve() != Path(os.environ["BALD_METER_MAIN"]).resolve()
            or "lto=thin" not in arguments):
        raise RuntimeError("unexpected root or release options")
    scratch = Path(os.environ["BALD_METER_SOURCE"])
    arguments[index] = str(scratch / "main.rs")
    target = Path(os.environ["CARGO_TARGET_DIR"]) / "x86_64-unknown-linux-gnu/release"
    types, = target.rglob("libbald_native_types-*.rlib")
    arguments.extend(["--extern", "bald_native_types=" + str(types)])
    with (scratch / "used").open("x") as log:
        print(types, file=log)
os.execvp(compiler, [compiler, *arguments])
