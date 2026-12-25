#!/usr/bin/env python3
"""Compile the Lean modules of verification/ that need nothing translated from Rust.

    scripts/check-reference-modules.py

Compiled modules are kept by content in BALD_LEAN_MODULES (default ~/.cache/bald-lean-modules, 1.3 GB), so a run
after a small change takes about a minute. The first takes 10 to 15. This finds a commit that breaks a module of
another stream, which the suites of its own stream may not compile. The proofs about translated crates, in
verification/aeneas/, are not part of it.
"""

import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
VERIFICATION = ROOT / "verification"
# It reads compiler output, which check-relr-proof.sh makes for it.
NEEDS_OUTPUT = {"RelrValidateText"}


def plain_modules():
    """The modules that import only each other and what comes with Lean."""
    imports = {path.stem: set(re.findall(r"^(?:public )?import (?:all )?(\S+)", path.read_text(), re.M))
               for path in VERIFICATION.glob("*.lean")}
    left_out = NEEDS_OUTPUT | {name for name, used in imports.items()
                               if any(m not in imports and m.split(".")[0] not in ("Init", "Lean", "Std") for m in used)}
    while more := {name for name, used in imports.items() if name not in left_out and used & left_out}:
        left_out |= more
    return sorted(imports.keys() - left_out), sorted(left_out)


def main():
    modules, left_out = plain_modules()
    print("reference-modules: left out", ", ".join(left_out), flush=True)
    kept = Path(os.environ.get("BALD_LEAN_MODULES") or Path.home() / ".cache/bald-lean-modules")
    kept.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as out:
        env = {**os.environ, "BALD_LEAN_MODULES": str(kept), "LEAN_PATH": out}
        run = subprocess.run([sys.executable, ROOT / "scripts/compile-lean.py", "--deps", *modules],
                             cwd=VERIFICATION, env=env)
    if run.returncode:
        sys.exit("reference-modules: a module does not compile")
    print(f"reference-modules: OK ({len(modules)} modules)")


if __name__ == "__main__":
    main()
