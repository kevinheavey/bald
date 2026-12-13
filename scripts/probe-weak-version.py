#!/usr/bin/env python3
"""Compare --as-needed weak version selection in Bald and both native drivers.

Run on Linux x86-64 with glibc, GNU as, ld.bfd, ld.lld and readelf.
Example: python3 scripts/probe-weak-version.py --bald target/debug/bald-elf

A supplies only a weakly requested name. B also supplies a required
function, so only B survives. With A first, LLD 18 and Bald's LLD
personality emit an unversioned weak import. GNU ld 2.44 and the GNU
personality request V2. glibc 2.41 then calls B's older V1 implementation
for the unversioned import if B also provides V1 at version index 2.

A second probe replaces the needed V2 with V3 after linking. GNU ld 2.44
and LLD 18.1.8 / 19.1.7 keep the requirement mandatory. Rust's LLD 23.1.1
and Bald's LLD personality set VER_FLG_WEAK and glibc warns but runs.
Prepend the appropriate bin directory to PATH to choose the reference LLD.

This is an execution probe. The Rust validator never runs the image.
"""

import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

from static_elf_verification import require


START = """.globl _start
.weak public
_start:
    call only_b@PLT
    call public@PLT
    mov %eax,%edi
    mov $60,%eax
    syscall
"""

ONLY_B = """.globl only_b
.type only_b,@function
only_b: ret
"""

FLAGS = ["--build-id=none", "--hash-style=both"]
LOADER = "/lib64/ld-linux-x86-64.so.2"


def definition(version, default):
    name = f"impl{version}"
    return f""".globl {name}
.type {name},@function
{name}: mov ${version}, %eax
ret
.symver {name},public{'@@' if default else '@'}V{version},remove
"""


def assemble(work, filename, source):
    source += '.section .note.GNU-stack,"",@progbits\n'
    subprocess.run(["as", "--64", "-o", filename], cwd=work, input=source, text=True, check=True)


def library(work, name, source, versions):
    # All four clients get the same providers, assembled and linked once.
    assemble(work, "provider.o", source)
    (work / "versions").write_text(versions)
    subprocess.run(["ld.bfd", *FLAGS, "-shared", "-soname", name, "--version-script=versions",
                    "-o", name, "provider.o"], cwd=work, check=True)


def probe(work, driver, bald, order):
    command = [driver]
    if bald:
        command.extend(["--no-fork", "--no-incremental", "--threads=1"])
    command.extend([*FLAGS, "-pie", "-e", "_start", "--dynamic-linker", LOADER,
                    "--enable-new-dtags", "-rpath", "$ORIGIN", "-o", "app", "main.o", "--as-needed", *order])
    subprocess.run(command, executable=bald, cwd=work, check=True, timeout=15)
    records = subprocess.check_output(["readelf", "-W", "-d", "--dyn-syms", "app"],
                                      cwd=work, text=True, env={**os.environ, "LC_ALL": "C"})
    require(re.findall(r"\(NEEDED\).*?\[(.*?)\]", records) == ["libb.so"], records)
    imports = re.findall(r"WEAK\s+DEFAULT\s+UND\s+(public\S*)", records)
    require(len(imports) == 1, records)
    # Isolate the fixture from inherited preload, library path and binding options.
    result = subprocess.run(["./app"], cwd=work, env={}, timeout=5)
    return imports[0], result.returncode


def replace_version(work, driver, bald):
    # The import is weak. Guard the call so an unresolved GOT word
    # returns zero without jumping to address zero.
    source = START.replace("call public@PLT", '''mov public@GOTPCREL(%rip),%rax
    test %rax,%rax
    jz 1f
    call *%rax
1:''')
    assemble(work, "main.o", source)
    library(work, "libb.so", definition(2, True) + ONLY_B, "V2 {};")
    link = probe(work, driver, bald, ["libb.so"])
    require(link == ("public@V2", 2), link)
    versions = subprocess.check_output(["readelf", "-W", "-V", "app"],
                                       cwd=work, text=True, env={**os.environ, "LC_ALL": "C"})
    flags = re.findall(r"Name: V2 +Flags: (\w+)", versions)
    require(flags in (["WEAK"], ["none"]), versions)
    library(work, "libb.so", definition(3, True) + ONLY_B, "V3 {};")
    run = subprocess.run(["./app"], cwd=work, env={}, capture_output=True, timeout=5)
    weak = flags == ["WEAK"]
    require(run.returncode == (0 if weak else 1) and b"V2" in run.stderr and b"not found" in run.stderr, run)
    return flags[0], run.returncode


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bald", type=Path, required=True)
    bald = parser.parse_args().bald.resolve(strict=True)
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        assemble(work, "main.o", START)
        library(work, "liba.so", definition(1, True), "V1 {};")
        for dual in (False, True):
            old = definition(1, False) if dual else ""
            library(work, "libb.so", old + definition(2, True) + ONLY_B, "V1 {}; V2 {};" if dual else "V2 {};")
            for order in (["liba.so", "libb.so"], ["libb.so", "liba.so"]):
                for driver in ("ld.bfd", "ld.lld"):
                    reference = probe(work, driver, None, order)
                    actual = probe(work, driver, bald, order)
                    label = f"{driver} B={'V1+V2' if dual else 'V2'} first={order[0]}"
                    print(f"{label} native={reference} bald={actual}")
                    require(actual == reference, f"{label} driver mismatch")
                    expected = 1 if dual and actual[0] == "public" else 2
                    dropped = driver == "ld.lld" and order[0] == "liba.so"
                    require(actual == ("public" if dropped else "public@V2", expected), label)
        for driver in ("ld.bfd", "ld.lld"):
            vendor = subprocess.check_output([driver, "--version"], text=True).splitlines()[0]
            reference = replace_version(work, driver, None)
            actual = replace_version(work, driver, bald)
            print(f"{vendor} V2 replaced by V3 native={reference} bald={actual}")
            require(actual == (("WEAK", 0) if driver == "ld.lld" else ("none", 1)), actual)
            if "LLD 23." in vendor or driver == "ld.bfd":
                require(reference == actual, vendor)
            elif "LLD 18." in vendor or "LLD 19." in vendor:
                require(reference == ("none", 1), vendor)


if __name__ == "__main__":
    main()
