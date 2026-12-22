#!/usr/bin/env python3
"""Check the Lean linkers for PE/COFF, WebAssembly and Mach-O.

Modules and tests are found by name, so that adding one needs no list to
edit. This checks which modules import which, compiles every module, then
runs the tests with LEAN_PATH naming the directory that holds the compiled
modules and commands. See clanker-docs/lean-linker-roadmap.md.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
VERIFICATION = ROOT / "verification"
CORE = "CoreLink"
FORMATS = {"pe": "PeLink", "wasm": "WasmLink", "macho": "MachoLink"}
# Older modules that the core may build on. They must not depend on a
# format's meaning. The formats reach them only through the core.
CORE_IMPORTS = {"RelrNumber"}
# Modules with these endings are commands and become executables.
COMMANDS = ("Main", "Replay")


def modules(prefix):
    return sorted(p.stem for p in VERIFICATION.glob(f"{prefix}*.lean"))


def forbidden(module, imported):
    """Whether `module` breaks a rule by importing `imported`."""
    if imported.split(".")[0] in ("Init", "Lean", "Std") or imported.startswith(CORE):
        return False
    if module.startswith(CORE):
        return imported not in CORE_IMPORTS
    return not any(module.startswith(p) and imported.startswith(p) for p in FORMATS.values())


def check_imports(names):
    errors = []
    for name in names:
        source = (VERIFICATION / f"{name}.lean").read_text()
        for match in re.finditer(r"^\s*(?:public\s+)?import\s+(?:all\s+)?([\w.]+)", source, re.MULTILINE):
            if forbidden(name, match[1]):
                errors.append(f"verification/{name}.lean: must not import {match[1]}")
    return errors


def run_test(path, env):
    return path, subprocess.run([sys.executable, path], cwd=ROOT, env=env, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--format", choices=FORMATS, action="append", help="check only this format and the core")
    parser.add_argument("--imports", action="store_true", help="check only the imports, without Lean")
    args = parser.parse_args()

    # A wrong import is an error whichever format was asked for.
    errors = check_imports([m for p in (CORE, *FORMATS.values()) for m in modules(p)])
    if errors:
        sys.exit("\n".join(errors) + "\nMove what two formats need into a CoreLink module.")
    if args.imports:
        return

    chosen = args.format or list(FORMATS)
    names = [m for p in (CORE, *(FORMATS[f] for f in chosen)) for m in modules(p)]
    subprocess.run([ROOT / "scripts/check-lean-version.sh"], check=True)
    with tempfile.TemporaryDirectory() as out:
        env = {**os.environ, "LEAN_PATH": out}
        command = [sys.executable, ROOT / "scripts/compile-lean.py", "--deps"]
        for name in names:
            command += ["--exe", name] if name.endswith(COMMANDS) else [name]
        subprocess.run(command, cwd=VERIFICATION, env=env, check=True)
        tests = [t for p in ("core", *chosen) for t in sorted(VERIFICATION.glob(f"{p}_link_*.py"))]
        failed = []
        with ThreadPoolExecutor(os.cpu_count()) as pool:
            for path, result in pool.map(lambda t: run_test(t, env), tests):
                print(f"== {path.name}\n{result.stdout}", end="", flush=True)
                if result.returncode:
                    failed.append(path.name)
    if failed:
        sys.exit(f"failed: {', '.join(failed)}")
    print(f"checked {len(names)} modules and {len(tests)} tests")


if __name__ == "__main__":
    main()
