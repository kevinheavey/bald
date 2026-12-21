"""Exercise native exception propagation in and out of Lean-linked shared objects."""

import argparse
from contextlib import chdir
from pathlib import Path
import shutil
import struct
import tempfile

from link_dynamic import damaged, sections
from link_dynamic_needed import needed
from link_dynamic_objects import link
from link_libc import ARGS
from link_libc_interop import CPP, RUST, NAMES, inspect as inspect_both
from link_libc_throw import execute
from link_reference_tools import rela_entries, require, run, symbol_name


TYPES = """
struct A { int left; };
struct B { int right; };
struct D : A, B {};
"""

LIBRARY = TYPES + """
static int cleanups;
struct Guard { ~Guard() { ++cleanups; } };
extern "C" int count(void) { return cleanups; }
extern "C" int local(int fail) {
    try {
        Guard g;
        if (fail) throw 42;
        return 1;
    } catch (int n) { return n; }
}
extern "C" int through(int (*callback)(int), int n) {
    try {
        Guard g;
        return callback(n);
    } catch (const B &b) { return b.right; }
}
extern "C" void escape(int x) {
    Guard g;
    throw D{{99},{x}};
}
"""

CLIENT = TYPES + """
extern "C" int count(), local(int), through(int (*)(int), int);
extern "C" void escape(int);
static int call(int x) {
    if (x == 10) throw D{{77},{10}};
    if (x == 12) throw 12;
    return x;
}
int main(int argc, char **) {
    if (argc == 1) return local(0);
    if (local(1) != 42 || count() != 1) return 2;
    if (through(call, 7) != 7 || through(call, 10) != 10) return 3;
    try { through(call, 12); return 4; }
    catch (int n) { if (n != 12 || count() != 4) return 5; }
    try { escape(42); }
    catch (const B &b) { return count() == 5 ? b.right : 6; }
    return 7;
}
"""


def compile_cpp(cc, file, body, *flags):
    run(cc, "-O2", "-std=c++17", *flags, "-x", "c++", "-c", "-", "-o", file, source=body)


def inspect(ref, library, options, symbolic):
    data = library.read_bytes()
    sec = sections(data)
    require(struct.unpack_from("<Q", data, 24)[0] == 0 and ".interp" not in sec, "unexpected entry")
    require({"libstdc++.so.6", "libgcc_s.so.1"} <= set(needed(library)), needed(library))
    rows = [(p, k, symbol_name(data, sec, i, True)) for p, _, k, i, _ in
            rela_entries(data, sec, ".rela.dyn")]
    [slot] = [p for p, k, name in rows if k == 1 and name == b"__gxx_personality_v0"]
    require(any(k == 1 and name == b"_ZTIi" for _, k, name in rows), "missing int RTTI")
    exposed = [p for p, k, name in rows if k == 1 and name == b"_ZTI1B"]
    require(bool(exposed) != symbolic, "wrong RTTI binding")
    for p in [slot, *exposed]:
        damaged(ref, library, options, ".rela.dyn", p-sec[".rela.dyn"][0]+12, "uncaught exception")
    for name in [".eh_frame", ".eh_frame_hdr", ".gcc_except_table", ".gnu.version_r"]:
        damaged(ref, library, options, name, 0, "uncaught exception")


def cpp(ref, cc, drivers):
    compile_cpp(cc, "client.o", CLIENT, "-fPIE")
    for i, flags in enumerate([[], ["-fno-plt", "-ffunction-sections"]]):
        compile_cpp(cc, "library.o", LIBRARY, "-fPIC", *flags)
        policy = ["-z", "now", "-Bsymbolic"] if i else ["-z", "lazy"]
        lib = Path(f"language-{i}.so")
        options = ["-z", "relro", *policy, "-shared", "-soname", lib, "library.o"]
        link(ref, lib, options)
        inspect(ref, lib, options, bool(i))
        client = Path(f"client-{i}")
        args = ["-rpath", "$ORIGIN", *ARGS, "client.o", "--as-needed", lib]
        link(ref, client, args)
        execute(client, [1, 42])
        # Link an independent executable against Lean's output, then use
        # an independently linked copy of the same library in that client.
        for driver in drivers:
            run("g++", driver, "-pie", "-Wl,-rpath,$ORIGIN", "-o", "other", "client.o", lib)
            execute(Path("other"), [1, 42])
            native = Path("other.so")
            binding = ["-Wl,-Bsymbolic"] if i else []
            run("g++", driver, "-shared", "-Wl,-soname,other.so", "-o", native,
                *binding, "library.o")
            run("g++", driver, "-pie", "-Wl,-rpath,$ORIGIN", "-o", "control", "client.o", native)
            execute(Path("control"), [1, 42])
        if not i:
            changed = bytearray(lib.read_bytes())
            sec = sections(changed)
            row = next(p for p, _, k, idx, _ in rela_entries(changed, sec, ".rela.dyn")
                       if k == 1 and symbol_name(changed, sec, idx, True) == b"__gxx_personality_v0")
            changed[row+12] ^= 1
            Path("bad.so").write_bytes(changed)
            run(ref, "--check", "bad.so", *options, failure="uncaught exception")
            # Keep the same SONAME, hash and version. A data row cannot
            # satisfy the advertised external personality function.
            changed = bytearray(lib.read_bytes())
            idx, = struct.unpack_from("<I", changed, row+12)
            changed[sec[".dynsym"][0]+24*idx+4] = 0x11
            Path("bad.so").write_bytes(changed)
            run(ref, "--check", client, *args[:-1], "bad.so", failure="uncaught exception")
            run(ref, "--repair", lib, "-o", "again.so", *options)
            require(Path("again.so").read_bytes() == lib.read_bytes(), "language repair mismatch")


def rust(ref, cc, drivers):
    libdir = Path(run("rustc", "--print", "target-libdir").strip())
    [runtime] = libdir.glob("libstd-*.so")
    run("rustc", "--edition=2024", "--crate-type=lib", "-Copt-level=2", "-Cprefer-dynamic",
        "-Cpanic=unwind", "-Crelocation-model=pic", "--emit=obj", RUST, "-o", "rust.o")
    compile_cpp(cc, "cpp.o", CPP.read_text().replace("int main()", 'extern "C" int entry()'), "-fPIC")
    run("gcc", "-O2", "-fPIE", "-c", "-x", "c", "-", "-o", "main.o",
        source="extern int entry(void); int main(void){return entry();}")
    for i in range(2):
        lib = Path(f"mixed-{i}.so")
        files = ["rust.o", "cpp.o"][::-1 if i else 1]
        args = ["-rpath", libdir, "-z", "now" if i else "lazy", "-shared", "-soname", lib,
                "--rust-std", runtime, *files]
        link(ref, lib, args)
        inspect_both(ref, lib, args, NAMES[::-1 if i else 1])
        for flag in drivers:
            run("gcc", flag, "-o", "caller", "-Wl,-rpath,$ORIGIN", "main.o", lib)
            execute(Path("caller"), [42])
            run("g++", flag, "-shared", "-Wl,-soname,native.so", "-o", "native.so",
                "-Wl,-rpath,"+str(libdir), *files, runtime, "-lgcc_s", "-pthread")
            run("gcc", flag, "-o", "other", "-Wl,-rpath,$ORIGIN", "main.o", "native.so")
            execute(Path("other"), [42])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--clang", default=shutil.which("clang-22") or "clang")
    args = parser.parse_args()
    ref = args.reference.resolve()
    bald = args.bald.resolve() if args.bald else None
    for cc in ["g++", args.clang]:
        with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
            drivers = ["-fuse-ld=bfd"]
            if bald:
                Path("bin").mkdir()
                Path("bin/ld").symlink_to(bald)
                drivers.append("-B./bin/")
            cpp(ref, cc, drivers)
            rust(ref, cc, drivers)
    print("Shared C++ catches, PLT unwinding, cross-DSO RTTI, Rust panics and cleanup passed")


if __name__ == "__main__":
    main()
