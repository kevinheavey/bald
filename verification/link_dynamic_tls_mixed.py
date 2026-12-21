"""Preserve TLS and ordinary lookup order in a DSO or a glibc executable."""

import argparse
from contextlib import chdir
from pathlib import Path
import shutil
import struct
import sys
import tempfile

from link_dynamic import damaged, sections
from link_dynamic_needed import needed
from link_dynamic_objects import link
from link_dynamic_tls_indirect import build
from link_libc import ARGS, exercise
from link_reference_tools import execute, rela_entries, require, run, symbol_name


# The array is large enough to distinguish a COPY from an ordinary GOT word.
APP = """
extern __thread int state;
extern int add(int), values[5];
int answer(void) { return add(++state) + ++values[4]; }
"""
LOAD = """
import ctypes, sys
lib = ctypes.CDLL(sys.argv[1])
assert lib.answer() == 42
assert lib.answer() == 44
"""


def library(ref, cc, name, body, *args, version=None):
    build(cc, name+".o", [], body)
    opts = ["--version", version] if version else []
    path = ["-rpath", "$ORIGIN"] if args else []
    link(ref, name+".so", [*path, "-shared", "-soname", name+".so", *opts,
                           name+".o", *args])


def reference(ref, stem, *opts):
    out = Path(stem).resolve()
    args = ["-rpath", "$ORIGIN", *opts]
    link(ref, out, args)
    return out, args


def native(bald, files, status=42):
    for flag in ["-fuse-ld=bfd"] + (["-B./bin/"] if bald else []):
        run("gcc", flag, "-pie", "-Wl,-rpath,$ORIGIN", "-Wl,-rpath-link,.", "-o", "other", *files)
        execute(Path("other"), status)


def regular(ref, bald, cc):
    library(ref, cc, "state", "__thread int state = 30;")
    library(ref, cc, "math", """
        int values[] = {1, 2, 3, 4, 5};
        int add(int n) { return n+5; }
        """, version="MATH_1")
    library(ref, cc, "unused", "int extra(void){return 8;}")
    build(cc, "main.o", ["-fPIE"], "extern int answer(void); int main(void){return answer();}")
    for mode, flags in enumerate([["-fPIE"], ["-fPIC", "-fno-plt"], ["-fPIC"]]):
        if not mode and cc != "gcc":
            flags.append("-fdirect-access-external-data")
        build(cc, "app.o", flags, APP)
        for order, libs in enumerate([["state.so", "math.so"], ["math.so", "state.so"]]):
            label = f"{mode}-{order}"
            now = ["-z", "now" if order else "lazy"]
            inputs = ["--as-needed", "app.o", "unused.so", *libs]
            out, args = reference(ref, "app-"+label, *now, *ARGS, "main.o", *inputs)
            exercise(out, b"")
            native(bald, ["main.o", "app.o", *libs])
            expected = ["libc.so.6", *libs] + (["ld-linux-x86-64.so.2"] if mode else [])
            require(needed(out) == expected, (out, needed(out)))
            require("MATH_1" in run("readelf", "-V", out), "lost ordinary version")
            image = out.read_bytes()
            sec = sections(image)
            rows = [(p, k, i) for p, _, k, i, _ in rela_entries(image, sec, ".rela.dyn")
                    if symbol_name(image, sec, i, True) == b"values"]
            [(p, kind, idx)] = rows
            require(kind == (6 if mode else 5), rows)
            if not mode:
                size, = struct.unpack_from("<Q", image, sec[".dynsym"][0]+24*idx+16)
                require(size == 20 and sec[".bss"][1] >= size, size)
            damaged(ref, out, args, ".rela.dyn", p+12-sec[".rela.dyn"][0], "uncaught exception")
            damaged(ref, out, args, ".gnu.version", 2*idx, "uncaught exception")
            run(ref, "--check", out, *args[:-2], *libs[::-1], failure="uncaught exception")
            if mode:
                client, _ = reference(ref, "client-"+label+".so", *now, "-shared", "-soname",
                                      "client.so", *inputs)
                require(needed(client) == expected[1:], needed(client))
                run(sys.executable, "-c", LOAD, client)
                for tool in ["ld.bfd"] + ([bald] if bald else []):
                    run(tool, "-o", "other.so", "-shared", "-rpath", "$ORIGIN", *now, *inputs)
                    run(sys.executable, "-c", LOAD, Path("other.so").resolve())


def competition(ref, bald, cc):
    library(ref, cc, "first", "__thread int token=37; int value(void){return 5;}")
    library(ref, cc, "second", "int value(void){return 6;} int tag(void){return 0;}")
    build(cc, "both.o", [], """
        extern int value(void), tag(void);
        extern __thread int token;
        int main(void) {return token + value() + tag();}
        """)
    for i, order in enumerate([["first.so", "second.so"], ["second.so", "first.so"]]):
        out, _ = reference(ref, "pick-"+str(i), *ARGS, "--as-needed", "both.o", *order)
        require(needed(out)[1:3] == order, needed(out))
        execute(out, 42+i)
        native(bald, ["both.o", *order], 42+i)
    library(ref, cc, "conflict", "int token=37;")
    run(ref, "-o", "bad", *ARGS, "both.o", "first.so", "second.so", "conflict.so",
        failure="conflicting TLS and ordinary names")


def functions(ref, bald, cc):
    # No TLS declaration in the client. The function in the library accesses
    # its own TLS. The ordinary dependency remains ahead of it in the scope.
    library(ref, cc, "getter", "__thread int n=37; int get(void){return n;}")
    build(cc, "wrap.o", [], """
        extern int get(void), add(int);
        int answer(void) {return add(get());}
        """)
    files = ["wrap.o", "math.so", "getter.so"]
    out, _ = reference(ref, "functions", *ARGS, "--as-needed", "main.o", *files)
    require(needed(out) == ["libc.so.6", *files[1:]], needed(out))
    exercise(out, b"")
    native(bald, ["main.o", *files])
    lib, _ = reference(ref, "functions.so", "-shared", "-soname", "functions.so",
                       "--as-needed", *files)
    require(needed(lib) == files[1:], needed(lib))
    result = run(sys.executable, "-c", "import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).answer())", lib)
    require(int(result) == 42, result)


def chain(ref, bald, cc):
    library(ref, cc, "inner", "int more(void){return 12;}", version="NEXT_1")
    library(ref, cc, "outer", "extern int more(void); int calc(void){return more();}", "inner.so")
    build(cc, "root.o", ["-fPIE"], """
        extern int calc(void);
        extern __thread int state;
        int main(void){return calc()+state;}
        """)
    files = ["root.o", "outer.so", "state.so"]
    out, _ = reference(ref, "chain", *ARGS, *files, "--runtime", "inner.so")
    require(needed(out) == ["libc.so.6", "outer.so", "state.so"], needed(out))
    exercise(out, b"")
    native(bald, files)
    run(ref, "-o", "missing", *ARGS, *files, failure="uncaught exception")
    library(ref, cc, "wrong", "int more(void){return 9;}")
    run(ref, "--check", out, "-rpath", "$ORIGIN", *ARGS, *files, "--runtime", "wrong.so",
        failure="uncaught exception")


def owner(ref, bald, cc):
    # The middle library owns PT_TLS while calling a versioned function
    # in a runtime-only ordinary dependency. Its own variable is public.
    library(ref, cc, "owner", """
        extern int more(void);
        __thread int own = 30;
        int answer(void) { return own + more(); }
        """, "inner.so")
    files = ["main.o", "owner.so"]
    out, opts = reference(ref, "owned", *ARGS, "--as-needed", *files, "--runtime", "inner.so")
    require(needed(out) == ["libc.so.6", "owner.so"], needed(out))
    exercise(out, b"")
    native(bald, files)
    run(ref, "--check", out, *opts[:-2], failure="uncaught exception")
    run(ref, "--check", out, *opts[:-1], "wrong.so", failure="uncaught exception")
    # The same SONAME and version with an object instead of a function
    # cannot satisfy the provider's PLT slot.
    build(cc, "object.o", [], "int more=12;")
    link(ref, "fake.so", ["-shared", "-soname", "inner.so", "--version", "NEXT_1", "object.o"])
    run(ref, "--check", out, *opts[:-1], "fake.so", failure="uncaught exception")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--clang", default=shutil.which("clang-22") or "clang")
    args = parser.parse_args()
    ref = args.reference.resolve()
    bald = args.bald.resolve() if args.bald else None
    for cc in ["gcc", args.clang]:
        with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
            if bald:
                Path("bin").mkdir()
                Path("bin/ld").symlink_to(bald)
            regular(ref, bald, cc)
            competition(ref, bald, cc)
            chain(ref, bald, cc)
            owner(ref, bald, cc)
            functions(ref, bald, cc)
    print("Mixed TLS and ordinary DSOs passed version, COPY, lookup order and runtime dependency checks")


if __name__ == "__main__":
    main()
