"""Check lazy archive extraction, PIE export versions and runtime binding together."""

import argparse
from contextlib import chdir
from itertools import permutations, product
from pathlib import Path
import subprocess
import tempfile

from link_dynamic_needed import needed
from link_libc import INTERP
from link_reference_tools import assemble, require, run


FORMS = {"bare": "", "at": "@V", "default": "@@V"}
PIE = ["-rpath", "$ORIGIN", "-pie", "--dynamic-linker", INTERP]


def inputs(all_definitions=False):
    forms = dict(FORMS)
    Path("versions.map").write_text("V { global: answer; };\n")
    if all_definitions:
        forms.update(other="@W", other_default="@@W")
        forms.update({name+"-weak": suffix for name, suffix in forms.items()})
        Path("other.map").write_text("W { global: answer; };\n")
    for form, suffix in forms.items():
        for tag, answer in [("archive", 77), ("lib", 42)]:
            label = "impl" if suffix else "answer"
            alias = f".symver impl,answer{suffix},remove" if suffix else ""
            assemble(f"{tag}-{form}", f"""
.text
{".weak" if form.endswith("-weak") else ".globl"} {label}
.type {label},@function
{label}: mov ${answer},%eax
ret
.size {label},.-{label}
{alias}
""")
        so = f"lib-{form}.so"
        script = "other.map" if suffix.endswith("W") else "versions.map"
        version = ["--version-script", script] if suffix else []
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
    return forms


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


def check(flavor, ref, bald, args, fallback=None):
    expected = observe([flavor], args, False)
    got = observe([ref, "--flavor", flavor], args, True)
    require(expected == got, (flavor, args, ref, expected, got))
    if bald:
        # Bald's GNU driver can satisfy a still-unresolved native request
        # with a backward archive extraction after the forward search.
        extended = expected
        if expected is None and fallback is not None:
            extended = observe([flavor], fallback, False)
        result = observe([bald, "--flavor", flavor], args, False)
        require(extended == result, (flavor, args, bald, extended, result))
    return expected


def orders(flavor, ref, bald, forms):
    count = 0
    for request, archive, shared, order, policy in product(
            ("bare", "at"), forms, forms, permutations(("caller", "archive", "library")), (False, True)):
        files = {"caller": f"main-{request}.o", "archive": f"archive-{archive}.a",
                 "library": f"lib-{shared}.so"}
        flags = [*PIE, *(["--as-needed"] if policy else [])]
        args = [*flags, *(files[k] for k in order)]
        fallback = None
        if flavor == "ld.bfd" and order.index("archive") < order.index("caller"):
            # Give GNU ld the unresolved request when it reaches the archive.
            # An as-needed library already discarded before the reference
            # remains unavailable. Keep any earlier retained DSO in scope.
            retry = list(order)
            if policy and order.index("library") < order.index("caller"):
                retry.remove("library")
            retry.remove("caller")
            retry.insert(retry.index("archive"), "caller")
            fallback = [*flags, *(files[k] for k in retry)]
        check(flavor, ref, bald, args, fallback)
        count += 1
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--all-definitions", action="store_true",
                        help="also vary weak binding and definitions at an unrelated version")
    options = parser.parse_args()
    ref = options.reference.resolve()
    bald = options.bald.resolve() if options.bald else None
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        forms = inputs(options.all_definitions)
        count = 0
        for flavor in ["ld.bfd", "ld.lld"]:
            count += orders(flavor, ref, bald, forms)
            for form, gc, timing in product(("bare", "default"), (False, True), ("lazy", "now")):
                flags = ["--gc-sections"] if gc else []
                args = [*flags, "-z", timing, *PIE, "main-bare.o", "--as-needed",
                        f"archive-{form}.a", f"lib-{form}.so"]
                result = check(flavor, ref, bald, args)
                require(result[:2] == (77, []), (flavor, args, result))
    require(count == (4800 if options.all_definitions else 432), count)
    print(f"Lean matched GNU and LLD archive selection, PIE exports, dependencies and exits in {count} cases")


if __name__ == "__main__":
    main()
