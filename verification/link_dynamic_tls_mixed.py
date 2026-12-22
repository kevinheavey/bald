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
from link_libc import ARGS, INTERP, exercise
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


def native(ref, bald, opts, files, status=42):
    for flag in ["-fuse-ld=bfd"] + (["-B./bin/"] if bald else []):
        run("gcc", flag, "-pie", "-Wl,-rpath,$ORIGIN", "-Wl,-rpath-link,.", "-o", "other", *files)
        execute(Path("other"), status)
        run(ref, "--compare-unwind", "other", *opts)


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
            native(ref, bald, args, ["main.o", "app.o", *libs])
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
                client, options = reference(ref, "client-"+label+".so", *now, "-shared", "-soname",
                                            "client.so", *inputs)
                require(needed(client) == expected[1:], needed(client))
                run(sys.executable, "-c", LOAD, client)
                for tool in ["ld.bfd"] + ([bald] if bald else []):
                    run(tool, "-o", "other.so", "--eh-frame-hdr", "-shared", "-soname", "client.so",
                        "-rpath", "$ORIGIN", *now, *inputs, INTERP)
                    run(ref, "--compare-tls", "other.so", *options, "--against", *libs)
                    run(ref, "--compare-unwind", "other.so", *options)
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
        out, opts = reference(ref, "pick-"+str(i), *ARGS, "--as-needed", "both.o", *order)
        require(needed(out)[1:3] == order, needed(out))
        execute(out, 42+i)
        native(ref, bald, opts, ["both.o", *order], 42+i)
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
    out, opts = reference(ref, "functions", *ARGS, "--as-needed", "main.o", *files)
    require(needed(out) == ["libc.so.6", *files[1:]], needed(out))
    exercise(out, b"")
    native(ref, bald, opts, ["main.o", *files])
    lib, opts = reference(ref, "functions.so", "-shared", "-soname", "functions.so",
                          "--as-needed", *files)
    require(needed(lib) == files[1:], needed(lib))
    for tool in ["ld.bfd"] + ([bald] if bald else []):
        run(tool, "-o", "other.so", "--eh-frame-hdr", *opts)
        run(ref, "--compare-unwind", "other.so", *opts)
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
    out, opts = reference(ref, "chain", *ARGS, *files, "--runtime", "inner.so")
    require(needed(out) == ["libc.so.6", "outer.so", "state.so"], needed(out))
    exercise(out, b"")
    native(ref, bald, opts, files)
    run(ref, "--compare-unwind", "other", *opts, "--against", "outer.so", "state.so")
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
    native(ref, bald, opts, files)
    run(ref, "--compare-unwind", "other", *opts, "--against", "owner.so")
    # A later command-line copy of the DT_NEEDED edge is available
    # for runtime lookup, without becoming a second direct dependency.
    again, _ = reference(ref, "retained", *ARGS, "--as-needed", *files, "inner.so")
    require(needed(again) == needed(out), "indirect dependency became direct")
    exercise(again, b"")
    run(ref, "--check", out, *opts[:-2], failure="uncaught exception")
    run(ref, "--check", out, *opts[:-1], "wrong.so", failure="uncaught exception")
    # The same SONAME and version with an object instead of a function
    # cannot satisfy the provider's PLT slot.
    build(cc, "object.o", [], "int more=12;")
    link(ref, "fake.so", ["-shared", "-soname", "inner.so", "--version", "NEXT_1", "object.o"])
    run(ref, "--check", out, *opts[:-1], "fake.so", failure="uncaught exception")


def copies(ref, bald, cc):
    # A direct executable reference and a pointer returned by the DSO
    # must name the same writable array, including its last word.
    direct = ["-fPIE"] + ([] if cc == "gcc" else ["-fdirect-access-external-data"])
    data = "int values[] = {1, 2, 3, 4, 5};"
    library(ref, cc, "both", data + """
        __thread int state = 3;
        int *last(void){ return values+4; }
        """)
    library(ref, cc, "pair", data + "__thread int state = 3;")
    for lib in ["both.so", "pair.so", "math.so"]:
        tst = "if (last() != values+4 || *last()!=6) return 1;" if lib == "both.so" else ""
        decl = "static __thread int state = 3;" if lib == "math.so" else "extern __thread int state;"
        build(cc, "copy.o", direct, decl + """
            static __thread volatile int seed = 31;
            extern int values[5], *last(void);
            int main(void) {
                ++values[4];
                """ + tst + """
                return ++seed + values[4] + ++state;
            }
            """)
        inputs = ["copy.o", lib]
        for gc in [[], ["--gc-sections"]]:
            out, opts = reference(ref, f"copy-{len(gc)}-{lib}", *gc, *ARGS, "--as-needed", *inputs)
            require(needed(out) == ["libc.so.6", lib], needed(out))
            exercise(out, b"")
            image = out.read_bytes()
            sec = sections(image)
            [(_, _, kind, idx, addend)] = [r for r in rela_entries(image, sec, ".rela.dyn")
                                           if symbol_name(image, sec, r[3], True) == b"values"]
            size, = struct.unpack_from("<Q", image, sec[".dynsym"][0]+24*idx+16)
            require((kind, size, addend) == (5, 20, 0), (kind, size, addend))
            damaged(ref, out, opts, ".dynsym", 24*idx+16, "uncaught exception")
            flags = ["-Wl,--gc-sections"] if gc else []
            native(ref, bald, opts, [*flags, *inputs])

    # A sole ordinary data reference retains a library with PT_TLS.
    build(cc, "only.o", direct, "extern int values[5]; int main(void){return 37+values[4];}")
    out, opts = reference(ref, "only", *ARGS, "only.o", "--as-needed", "pair.so")
    require(needed(out) == ["libc.so.6", "pair.so"], needed(out))
    exercise(out, b"")
    native(ref, bald, opts, ["only.o", "pair.so"])
    image = bytearray(Path("pair.so").read_bytes())
    sec = sections(image)
    [idx] = [i for i in range(1, sec[".dynsym"][1]//24)
             if symbol_name(image, sec, i, True) == b"values"]
    for size in (0, 1 << 63):
        struct.pack_into("<Q", image, sec[".dynsym"][0]+24*idx+16, size)
        Path("broken.so").write_bytes(image)
        run(ref, "-o", "invalid-copy", *ARGS, "only.o", "--as-needed", "broken.so",
            failure="uncaught exception")
        require(not Path("invalid-copy").exists(), "published a malformed COPY source")

    # Keep the language certificate on the COPY path even without
    # imported TLS. The value thrown comes from the application copy.
    run("g++" if cc == "gcc" else cc, *direct, "-O1", "-x", "c++", "-c", "-o", "throw.o", "-",
        source="""
        extern "C" int values[5];
        int main() {
            try { throw values[4]; }
            catch (int n) { return n + 37; }
        }
        """)
    out, opts = reference(ref, "throw-copy", "--gc-sections", *ARGS, "throw.o", "math.so")
    exercise(out, b"")
    require("R_X86_64_COPY" in run("readelf", "-Wr", out), "missing exception input copy")
    damaged(ref, out, opts, ".gcc_except_table", 0, "uncaught exception")
    native(ref, bald, opts, ["-Wl,--gc-sections", "throw.o", "math.so", "-lstdc++"])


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
            copies(ref, bald, cc)
    print("Mixed TLS and ordinary DSOs passed version, COPY, lookup order and runtime dependency checks")


if __name__ == "__main__":
    main()
