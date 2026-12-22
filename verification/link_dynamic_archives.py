"""Check lazy archive extraction, PIE export versions and runtime binding together."""

import argparse
from contextlib import chdir
from itertools import product
from pathlib import Path
import subprocess
import tempfile

from link_dynamic_needed import needed
from link_libc import INTERP
from link_reference_tools import assemble, require, run


FORMS = {"bare": "", "at": "@V", "default": "@@V"}
PIE = ["-rpath", "$ORIGIN", "-pie", "--dynamic-linker", INTERP]


def inputs():
    Path("versions.map").write_text("V { global: answer; };\n")
    for form, suffix in FORMS.items():
        for tag, answer in [("archive", 77), ("lib", 42)]:
            label = "impl" if suffix else "answer"
            alias = f".symver impl,answer{suffix},remove" if suffix else ""
            assemble(f"{tag}-{form}", f"""
.text
.globl {label}
.type {label},@function
{label}: mov ${answer},%eax
ret
.size {label},.-{label}
{alias}
""")
        so = f"lib-{form}.so"
        version = ["--version-script", "versions.map"] if suffix else []
        run("ld.bfd", "-shared", "-soname", so, "-o", so, *version, f"lib-{form}.o")
        run("ar", "crs", f"archive-{form}.a", f"archive-{form}.o")
    for form, target in [("bare", "answer"), ("at", "impl")]:
        alias = ".symver impl,answer@V" if form == "at" else ""
        assemble(f"main-{form}", f"""
.text
.globl _start
.type _start,@function
_start: call {target}@PLT
mov %eax,%edi
mov $60,%eax
syscall
.size _start,.-_start
{alias}
""")


def observe(cmd, args, verify):
    out = Path("app")
    out.unlink(missing_ok=True)
    result = subprocess.run([*cmd, "-o", out, *args], capture_output=True, text=True, timeout=30)
    if result.returncode:
        require(result.returncode > 0 and result.stderr, (cmd, args, result))
        if verify:
            require("unresolved import" in result.stderr and not out.exists(), (args, result.stderr))
        return None
    if verify:
        run(*cmd, "--check", out, *args)
    table = run("readelf", "-W", "--dyn-syms", out)
    exports = [r.split()[7] for r in table.splitlines() if "answer" in r and "UND" not in r]
    status = subprocess.run(["./app"], env={}, timeout=10).returncode
    require(status in (42, 77), (cmd, args, status))
    return status, needed(out), exports


def check(flavor, ref, bald, args):
    expected = observe([flavor], args, False)
    for tool in [ref, bald]:
        if tool:
            got = observe([tool, "--flavor", flavor], args, tool == ref)
            require(expected == got, (flavor, args, tool, expected, got))
    return expected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path)
    options = parser.parse_args()
    ref = options.reference.resolve()
    bald = options.bald.resolve() if options.bald else None
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        inputs()
        for flavor in ["ld.bfd", "ld.lld"]:
            for request, archive, shared, reverse, policy in product(
                    ("bare", "at"), FORMS, FORMS, (False, True), (False, True)):
                pair = [f"archive-{archive}.a", f"lib-{shared}.so"]
                if reverse:
                    pair.reverse()
                flags = ["--as-needed"] if policy else []
                check(flavor, ref, bald, [*PIE, f"main-{request}.o", *flags, *pair])
            for form, gc, timing in product(("bare", "default"), (False, True), ("lazy", "now")):
                flags = ["--gc-sections"] if gc else []
                args = [*flags, "-z", timing, *PIE, "main-bare.o", "--as-needed",
                        f"archive-{form}.a", f"lib-{form}.so"]
                result = check(flavor, ref, bald, args)
                require(result[:2] == (77, []), (flavor, args, result))
            # An earlier LLD archive stays available to a later regular file.
            for pair in [["main-bare.o", "lib-bare.so"], ["lib-bare.so", "main-bare.o"]]:
                check(flavor, ref, bald, [*PIE, "archive-bare.a", *pair])
    print("Lean matched GNU and LLD archive selection, versioned PIE exports, dependencies and exits")


if __name__ == "__main__":
    main()
