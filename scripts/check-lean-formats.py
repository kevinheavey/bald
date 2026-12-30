#!/usr/bin/env python3
"""Check the Lean linkers for PE/COFF, WebAssembly and Mach-O.

Modules and tests are found by name, so that adding one needs no list to
edit. This checks which modules import which, compiles every module, then
runs the tests from the root of the checkout. It gives them these variables:

  LEAN_PATH  the directory of compiled modules and commands
  LLD_DIR    the pinned LLD as `ld.lld`, `lld-link`, `wasm-ld` and `ld64.lld`
  BALD_DIR   Bald under the same names, built from this checkout. `ld.lld` is
             the PE linker, and Bald is also there as `ld`. Set it beforehand to use another build.

Clang takes either linker directory with `-fuse-ld=lld -B`. Ubuntu's MinGW GCC
ignores both options and runs GNU ld, so take its link command from `gcc -###`.
A test must fail if a tool is missing, or CI would pass without running it.
See clanker-docs/lean-linker-roadmap.md.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

from reference_lld import reference_lld_dir

ROOT = Path(__file__).resolve().parent.parent
VERIFICATION = ROOT / "verification"
CORE = "CoreLink"
FORMATS = {"pe": "PeLink", "wasm": "WasmLink", "macho": "MachoLink"}
# Older modules that the core may build on. They must not depend on a
# format's meaning. The formats reach them only through the core.
CORE_IMPORTS = {"RelrNumber"}
# The names that compiler drivers and users call each linker by.
LINKERS = {"pe": ("ld.lld", "lld-link"), "wasm": ("wasm-ld",), "macho": ("ld64.lld",)}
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


def build_bald(formats, out):
    """Build Bald for `formats` and name it in `out` as LLD is named."""
    packages = [arg for f in formats for arg in ("-p", f"bald-{f}")]
    metadata = subprocess.run(["cargo", "metadata", "--locked", "--no-deps", "--format-version=1"], cwd=ROOT,
                              check=True, stdout=subprocess.PIPE, text=True).stdout
    # Without LTO, which these links leave out, the build needs no LLVM.
    subprocess.run(["cargo", "build", "--quiet", "--locked", "--no-default-features", *packages], cwd=ROOT, check=True)
    for f in formats:
        # Under GNU ld's name, Bald links PE files as that does.
        for name in (*LINKERS[f], *(("ld",) if f == "pe" else ())):
            (out / name).symlink_to(Path(json.loads(metadata)["target_directory"], "debug", f"bald-{f}"))


def run_test(path, env):
    start = time.monotonic()
    result = subprocess.run([sys.executable, path], cwd=ROOT, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return path, result, time.monotonic() - start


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
    tests = [t for p in ("core", *chosen) for t in sorted(VERIFICATION.glob(f"{p}_link_*.py"))]
    with tempfile.TemporaryDirectory() as out, tempfile.TemporaryDirectory() as bald, ThreadPoolExecutor() as pool:
        env = {**os.environ, "LEAN_PATH": out}
        build = None
        if tests:
            env["LLD_DIR"] = str(reference_lld_dir())
            if not env.get("BALD_DIR"):
                env["BALD_DIR"] = bald
                build = pool.submit(build_bald, chosen, Path(bald))
        command = [sys.executable, ROOT / "scripts/compile-lean.py", "--deps", "--opt", "2"]
        command += [n for n in names if not n.endswith(COMMANDS)]
        command += [arg for n in names if n.endswith(COMMANDS) for arg in ("--exe", n)]
        subprocess.run(command, cwd=VERIFICATION, env=env, check=True)
        if build:
            build.result()
        # Lean's own Clang has no headers or libraries for these targets.
        lean = subprocess.check_output(["lean", "--print-prefix"], cwd=VERIFICATION, text=True).strip()
        env["PATH"] = os.pathsep.join(d for d in env["PATH"].split(os.pathsep)
                                      if Path(d).resolve() != Path(lean, "bin").resolve())
        failed = []
        with ThreadPoolExecutor(os.cpu_count()) as runners:
            for path, result, seconds in runners.map(lambda t: run_test(t, env), tests):
                print(f"== {path.name} ({seconds:.0f} s)\n{result.stdout}", end="", flush=True)
                if result.returncode:
                    failed.append(path.name)
    if failed:
        sys.exit(f"failed: {', '.join(failed)}")
    print(f"checked {len(names)} modules and {len(tests)} tests")


if __name__ == "__main__":
    main()
