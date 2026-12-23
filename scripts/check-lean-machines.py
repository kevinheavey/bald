#!/usr/bin/env python3
"""Check the Lean ELF system linker on machines other than x86-64.

Builds the linker and its proofs, then links and runs C, C++ and Rust programs
in QEMU, as described in clanker-docs/system-link.md. Every machine needs its
cross compiler, qemu-user-static and Rust target. `--arch` picks some of them.
"""

import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from reference_lld import reference_lld_dir

ROOT = Path(__file__).resolve().parent.parent
MACHINES = ("aarch64", "riscv64", "loongarch64", "ppc64le", "i386", "x32", "arm", "s390x", "m68k", "sh4", "ppc32", "sparc64")
TESTS = ("system_link_arch.py", "system_link_arch_languages.py")
# This one compares files of other linkers for i386 and ARM.
COMPARISON = "system_link_compare_plain.py"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--arch", action="append", choices=MACHINES, help="check only this machine")
    args = parser.parse_args()
    subprocess.run([ROOT/"scripts/check-lean-version.sh"], check=True)
    with tempfile.TemporaryDirectory() as out:
        env = {**os.environ, "LEAN_PATH": out}
        # Neither build keeps every processor busy.
        build = subprocess.Popen(["cargo", "build", "--quiet", "--locked", "-p", "bald-elf", "--no-default-features"],
                                 cwd=ROOT)
        subprocess.run([sys.executable, ROOT/"scripts/compile-lean.py", "--deps", "--opt=1", "--exe", "LinkReferenceLinker",
                        "--exe", "LinkReferenceCompare", "LinkReferenceCommandProofs", "SystemLinkMachineProofs"],
                       cwd=ROOT/"verification", env=env, check=True)
        if build.wait():
            sys.exit("Bald did not build")
        bald = Path(os.environ.get("CARGO_TARGET_DIR", ROOT/"target"), "debug/bald-elf")
        arches = args.arch or MACHINES
        runs = [(test, [f"--arch={a}" for a in arches]) for test in TESTS]
        if {"i386", "arm"} <= set(arches):
            runs.append((COMPARISON, []))
        for test, more in runs:
            subprocess.run([sys.executable, ROOT/"verification"/test, Path(out, "LinkReferenceLinker"), "--bald", bald,
                            # Lean's own Clang can come first in PATH, without these targets.
                            "--clang", os.environ.get("CLANG", "clang"), "--lld", reference_lld_dir()/"ld.lld", *more],
                           cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
