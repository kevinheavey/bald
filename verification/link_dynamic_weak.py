"""Weak definitions and optional function and object imports in real glibc loads."""

import argparse
from contextlib import chdir
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from link_dynamic import damaged, sections
from link_dynamic_got import relocations
from link_dynamic_objects import compile_c, link
from link_libc import ARGS
from link_reference_tools import require, run


CLIENT = """
extern long weak_hook(long) __attribute__((weak));
extern long weak_counter __attribute__((weak));
long *maybe = &weak_counter;
long observe(void) {return weak_hook && &weak_counter ? weak_hook(weak_counter) : 7;}
"""

CHECK = """
import ctypes as c
import sys
lib = c.CDLL(sys.argv[1])
p = c.POINTER(c.c_long).in_dll(lib, "maybe")
print(lib.observe(), p[0] if p else None)
"""


def exercise(out, expected):
    for env in [[], ["LD_BIND_NOW=1"], ["LD_BIND_NOT=1"]]:
        for override, result in [([], expected), (["LD_PRELOAD="+str(Path("other.so").resolve())], "33 11")]:
            actual = run("env", "-i", *env, *override, sys.executable, "-c", CHECK, out)
            require(actual == result+"\n", (out, env, override, actual))


def definitions(ref, tools, cc):
    for obj, code in [
        ("one.o", "long weak_counter=21; long weak_hook(long n){return 2*n;}"),
        ("two.o", "long weak_counter=10; long weak_hook(long n){return 3*n;}"),
        ("strong.o", "long weak_counter=12; long weak_hook(long n){return 4*n;}"),
    ]:
        if obj != "strong.o":
            code = "#pragma weak weak_counter\n#pragma weak weak_hook\n"+code
        compile_c(cc, obj, code)
    for i, (objects, result) in enumerate([
        (["one.o", "two.o"], "42 21"), (["two.o", "one.o"], "30 10"),
        (["one.o", "strong.o"], "48 12"), (["strong.o", "one.o"], "48 12"),
    ]):
        flags = ["-shared", "-soname", "local.so", *objects, "client.o"]
        for name, tool in tools:
            out = Path(f"local-{name}-{i}.so").resolve()
            run(tool, "-o", out, *flags)
            if tool == ref:
                run(ref, "--check", out, *flags)
            symbols = run("readelf", "-WsD", out)
            rows = [r for r in symbols.splitlines() if "weak_" in r]
            binding = "GLOBAL" if "strong.o" in objects else "WEAK"
            require(len(rows) == 2 and all(binding in r for r in rows), rows)
            exercise(out, result)


def optional(ref, tools, cc):
    compile_c(cc, "provider.o", "long weak_counter=21; long weak_hook(long n){return 2*n;}")
    compile_c(cc, "other.o", "long weak_counter=11; long weak_hook(long n){return 3*n;}")
    for name in ["other", "provider"]:
        link(ref, name+".so", ["-shared", "-soname", name+".so", "--version", "OPTIONAL", name+".o"])
    run(cc, "-O2", "-fPIC", "-x", "c", "-c", "-o", "client.o", "-", source=CLIENT)
    src = Path("client.o").read_bytes()
    # A CMPQ has one more byte after its displacement than MOV or CALL.
    fields = [off for off, info, a in relocations(src, ".rela.text") if info % 2**32 == 9 and a == -5]
    require(bool(fields), cc)
    for libraries, result in [([], "7 None"), (["provider.so"], "42 21")]:
        flags = ["-rpath", "$ORIGIN", "-shared", "-soname", "use.so", "client.o", *libraries]
        for name, tool in tools:
            out = Path(f"optional-{name}-{len(libraries)}.so").resolve()
            run(tool, "-o", out, *flags)
            run(ref, "--compare-got", out, *flags)
            if tool == ref:
                run(ref, "--check", out, *flags)
                damaged(ref, out, flags, ".text", fields[0]+4, "changed caller", "--compare-got")
                damaged(ref, out, flags, ".dynsym", 24+4, "uncaught exception")
            rows = [r for r in run("readelf", "-WsD", out).splitlines() if "weak_" in r]
            require(len(rows) == 2 and all("WEAK" in r and ("@OPTIONAL" in r) == bool(libraries)
                                          for r in rows), rows)
            exercise(out, result)

    code, _ = sections(src)[".text"]
    # Both cmpq $0 and cmpq $1 are legal weak-address tests. A
    # different immediate must change the exact caller certificate.
    changed = bytearray(src)
    changed[code+fields[0]+4] ^= 1
    Path("immediate.o").write_bytes(changed)
    args = ["-rpath", "$ORIGIN", "-shared", "-soname", "use.so", "immediate.o"]
    run(ref, "--check", "optional-lean-0.so", *args, failure="uncaught exception")
    link(ref, "immediate.so", args)
    image = Path("immediate.so").read_bytes()
    require(image[sections(image)[".text"][0]+fields[0]+4] == changed[code+fields[0]+4],
            "lost CMPQ immediate")
    j = next(i for i, (off, _, _) in enumerate(relocations(src, ".rela.text")) if off == fields[0])
    for position in [code+fields[0]-1, sections(src)[".rela.text"][0]+24*j+16]:
        bad = bytearray(src)
        bad[position] ^= 1
        Path("invalid.o").write_bytes(bad)
        run(ref, "-o", "bad", "-shared", "-soname", "use.so", "invalid.o", failure="GOTPCREL")

    # A mandatory use from another file strengthens the shared row.
    compile_c(cc, "required.o", "extern long weak_hook(long); long must(void){return weak_hook(5);}")
    for idx, files in enumerate([["client.o", "required.o"], ["required.o", "client.o"]]):
        flags = ["-shared", "-soname", "required.so", *files]
        run(ref, "-o", "bad", "--no-undefined", *flags, failure="unresolved import")
        out = Path(f"required-{idx}.so")
        link(ref, out, [*flags, "provider.so"])
        [hook] = [r for r in run("readelf", "-WsD", out).splitlines() if "weak_hook" in r]
        require("GLOBAL" in hook and "weak_hook@OPTIONAL" in hook, hook)
    require(not Path("bad").exists(), "published invalid weak input")

    compile_c(cc, "main.o", "extern long observe(void); int main(void){return observe();}")
    out = Path("weak-pie").resolve()
    link(ref, out, [*ARGS, "main.o", "client.o"])
    for env, expected in [({}, 7), ({"LD_PRELOAD": str(Path("other.so").resolve())}, 33)]:
        p = subprocess.run([out], env=env, capture_output=True, timeout=10)
        require((p.returncode, p.stdout, p.stderr) == (expected, b"", b""), p)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--clang", default=shutil.which("clang-22") or "clang")
    args = parser.parse_args()
    ref = args.reference.resolve()
    tools = [("lean", ref), ("gnu", "ld.bfd")]
    if args.bald:
        tools.append(("bald", args.bald.resolve()))
    for cc in ["gcc", args.clang]:
        with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
            optional(ref, tools, cc)
            definitions(ref, tools, cc)
    print("Lean weak selection, optional versioned imports, zero GOT checks and preloads passed")


if __name__ == "__main__":
    main()
