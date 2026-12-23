"""Exercise GNU thin and BSD archives at TLS and exception links."""

import argparse
from contextlib import chdir
from pathlib import Path
import shutil
import struct
import tempfile

from link_dynamic_exceptions import compile_cpp
from link_dynamic_objects import link
from link_libc_throw import execute
from link_reference_bsd import encode, member, short
from link_reference_tools import compare_file, compare_linked, driver_arguments, hosted, require, run, sym64


CLIENT = """
extern int raise_value(int);
int main(int argc, char **argv) { return raise_value(argc); }
"""
HANDLER = """
extern "C" int adjust(int);
extern "C" int read_value(void);
extern "C" int raise_value(int n) {
    try {
        if (n == 1) return 1;
        throw adjust(read_value());
    } catch (int v) { return v; }
}
"""
RUST = """
#![no_std]
#[unsafe(no_mangle)]
pub extern "C" fn adjust(n: i32) -> i32 { n.wrapping_add(5) }
"""
GET = "extern __thread int value; int read_value(void) {return value;}"
DORMANT = "extern int missing(void); int unused(void) {return missing();}"
OPTIONS = ["--gc-sections", "-z", "pack-relative-relocs"]
FLAGS = ["-Wl,--gc-sections,-z,pack-relative-relocs"]
TLS = "long-thread-local-definition.o"
ROWS = [(TLS, "value"), ("unused.o", "unused"), ("get.o", "read_value")]


def compile_c(cc, name, code):
    run(cc, "-O2", "-c", "-fPIC", "-x", "c", "-", "-o", name, source=code)


def archives(cc, rustc):
    compile_c(cc, "main.o", CLIENT)
    Path("lib").mkdir()
    with chdir("lib"):
        compile_c(cc, TLS, "__thread int value = 37;")
        compile_c(cc, "unused.o", DORMANT)
        compile_c(cc, "get.o", GET)
        compile_cpp("g++" if cc == "gcc" else cc, "throw.o", HANDLER, "-fPIC")
        run(rustc, "--edition=2024", "--crate-name=adder", "--crate-type=rlib",
            "-Copt-level=2", "-Cforce-unwind-tables=yes", "-", "-o", "add.rlib", source=RUST)
        rows = [obj for obj, _ in ROWS]
        run("ar", "rcs", "vars.a", *rows)
        run("ar", "rcsT", "thin.a", *rows)
        run("ar", "rcsT", "nested.a", "vars.a")
        run("ar", "rcsT", "handler.a", "throw.o", "add.rlib")
        compile_c(cc, "alternate.o", "__thread int value = 99;")
        run("ar", "rcs", "alternate.a", "alternate.o")
        Path("wide.a").write_bytes(sym64(Path("thin.a")))
        for size in [4, 8]:
            for order in ["physical", "sorted"]:
                table = short if size == 4 else member
                Path(f"{order}{size}.a").write_bytes(encode(ROWS, size, table, member, order))


def selection(ref, drivers):
    inputs = ["main.o", "lib/handler.a"]
    expected = None
    for name in ["vars", "thin", "nested", "wide", "physical4", "sorted4", "physical8", "sorted8"]:
        out = Path("program-"+name)
        library = f"lib/{name}.a"
        args = hosted(*OPTIONS, *inputs, library)
        link(ref, out, args)
        execute(out, [1, 42])
        if name == "vars":
            expected = out.read_bytes()
        require(out.read_bytes() == expected, ("unexpected extraction order", name))
        for driver in drivers:
            # BFD only recognizes the short, unsorted 32-bit BSD index.
            native = "lib/vars.a" if driver == "-fuse-ld=bfd" and name in (
                "sorted4", "physical8", "sorted8") else library
            run("g++", driver, "-pie", *FLAGS, *inputs, native, "-o", "other")
            execute(Path("other"), [1, 42])
            compare_linked(ref, "other")
    # The thin members have nonzero slots in the combined pool. The
    # first archive must win over the later duplicate TLS definition.
    pool = ["lib/sorted8.a", "lib/handler.a", "lib/alternate.a", "main.o"]
    early = hosted(*OPTIONS, *pool)
    run(ref, "-o", "early", *early, failure="undefined reference to `raise_value'")
    run(ref, "--flavor", "ld.lld", "-o", "early", *early)
    compare_file(ref, "early", "--flavor", "ld.lld", *early)
    execute(Path("early"), [1, 42])
    if Path("bin/ld.lld").exists():
        run("g++", "-B./bin/", "-fuse-ld=lld", "-pie", *FLAGS, *pool, "-o", "native-early")
        execute(Path("native-early"), [1, 42])
        # GNU ld only searches an archive for what comes before it.
        same = driver_arguments("g++", "-pie", *FLAGS, "main.o", "-Wl,--start-group", *pool[:-1], "-Wl,--end-group")
        compare_file(ref, "native-early", *same)


def shared(ref, cc, drivers):
    # A regular PIC object pulls both an archived C++ handler and
    # the getters it needs. The executable sees only the public entry.
    compile_c(cc, "entry.o", "extern int raise_value(int); int entry(int x) {return raise_value(x);}")
    compile_c(cc, "client.o", CLIENT.replace("raise_value", "entry"))
    inputs = ["entry.o", "lib/handler.a", "lib/thin.a"]
    library = ["-shared", "-Wl,--gc-sections,-soname,catch.so", *inputs]
    link(ref, "catch.so", driver_arguments("g++", *library))
    client = hosted("-rpath", "$ORIGIN", "client.o", "catch.so")
    link(ref, "caller", client)
    execute(Path("caller"), [1, 42])
    Path("native").mkdir()
    for driver in drivers:
        run("g++", driver, *library, "-o", "native/catch.so")
        compare_linked(ref, "native/catch.so")
        run("g++", driver, "-pie", "-Wl,-rpath,$ORIGIN/native", "client.o", "native/catch.so",
            "-o", "control")
        execute(Path("control"), [1, 42])
        compare_linked(ref, "control")


def malformed(ref):
    # The members say what they define, so a wrong index changes nothing, as in LLD.
    args = hosted(*OPTIONS, "main.o", "lib/handler.a", "lib/bad.a")
    expected = Path("program-vars").read_bytes()
    for name in ["thin", "physical4", "sorted8"]:
        data = bytearray(Path(f"lib/{name}.a").read_bytes())
        if name == "thin":
            pos = 75  # Last byte of the first big-endian header offset.
        else:
            start = 68 + (int(data[11:24]) if data[8:11] == b"#1/" else 0)
            pos = start + 2*int(name[-1])  # First little-endian header offset.
        data[pos] ^= 1
        Path("lib/bad.a").write_bytes(data)
        run(ref, "-o", "indexed", *args)
        require(Path("indexed").read_bytes() == expected, ("used a wrong index", name))
    data = bytearray(Path("lib/nested.a").read_bytes())
    first, = struct.unpack_from(">I", data, 72)
    colon = data.index(b":", first, first+16)
    data[colon+1:first+16] = b"9".ljust(first+15-colon)
    Path("lib/bad.a").write_bytes(data)
    run(ref, "-o", "bad", *args, failure="no archive member at 9")
    require(not Path("bad").exists(), "published a corrupt archive")


def rebuild(ref, cc):
    args = hosted(*OPTIONS, "main.o", "lib/handler.a", "lib/thin.a")
    link(ref, "before", args)
    compile_c(cc, Path("lib") / TLS, "__thread int value = 38;")
    compare_file(ref, "before", *args, failure="link-reference: ")
    link(ref, "edited", args)
    execute(Path("edited"), [1, 43])
    # The index still lists the old export of a dormant member.
    compile_c(cc, "lib/unused.o", "int other;")
    link(ref, "stale", args)
    require(Path("stale").read_bytes() == Path("edited").read_bytes(), "a dormant member changed the program")
    Path("lib/unused.o").unlink()
    run(ref, "-o", "bad", *args, failure="file: lib/unused.o")
    require(not Path("bad").exists(), "published with stale inputs")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--clang", default=shutil.which("clang-22") or "clang")
    args = parser.parse_args()
    ref = args.ref.resolve()
    bald = args.bald.resolve() if args.bald else None
    rustc = Path(run("rustc", "--print", "sysroot").strip()) / "bin" / "rustc"
    for cc in ["gcc", args.clang]:
        with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
            drivers = ["-fuse-ld=bfd"]
            if bald:
                Path("bin").mkdir()
                Path("bin/ld").symlink_to(bald)
                Path("bin/ld.lld").symlink_to(bald)
                drivers.append("-B./bin/")
            archives(cc, rustc)
            selection(ref, drivers)
            shared(ref, cc, drivers)
            malformed(ref)
            rebuild(ref, cc)
    print("Thin and BSD archives passed runtime selection, TLS changes and unwind checks")


if __name__ == "__main__":
    main()
