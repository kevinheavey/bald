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
from link_reference_tools import at, rela_entries, require, run, symbol_name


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


def check_provider(ref, control, options, native, expected):
    # Check the independent client with its own dependency. Then have
    # Lean link a fresh client directly against that same native DSO.
    run(ref, "--compare-unwind", control, *options, "--against", native)
    local = native.with_suffix(".client")
    link(ref, local, [*options[:-1], native])
    execute(local, expected)
    local.unlink()


def corrupt_crt(ref, native, options):
    data = native.read_bytes()
    sec = sections(data)
    p, n = sec[".dynamic"]
    tags = {struct.unpack_from("<Q", data, i)[0]: i for i in range(p, p+n, 16)}
    init = struct.unpack_from("<Q", data, tags[25]+8)[0]
    syms, length = sec[".dynsym"]
    ids = {symbol_name(data, sec, i, True): i for i in range(1, length//24)}
    rows = list(rela_entries(data, sec, ".rela.dyn"))
    [ctor] = [p for p, target, k, _, _ in rows if target == init and k == 8]
    gmon = ids[b"__gmon_start__"]
    fini = ids[b"__cxa_finalize"]
    [slot] = [p for p, _, k, i, _ in rows if k == 6 and i == gmon]
    # The version used by pthread_create must stay strong even when
    # the finalizer is allowed its own weak version requirement.
    ver, _ = sec[".gnu.version_r"]
    flags = []
    while True:
        _, count, _, aux, following = struct.unpack_from("<HHIII", data, ver)
        pos = ver+aux
        for _ in range(count):
            _, _, _, name, step = struct.unpack_from("<IHHII", data, pos)
            if data.startswith(b"GLIBC_2.34\0", sec[".dynstr"][0]+name):
                flags.append(pos+4)
            pos += step
        if not following:
            break
        ver += following
    [strong] = flags
    for pos, fmt, value in [
            (tags[12]+8, "Q", init), (tags[13]+8, "Q", init), (tags[25]+8, "Q", init+1),
            (tags[26]+8, "Q", init), (tags[28]+8, "Q", 7), (tags[27], "Q", 33),
            (ctor+16, "Q", init), (ctor+8, "I", 1), (slot+8, "I", 1),
            (slot+12, "I", ids[b"_ITM_registerTMCloneTable"]), (syms+24*gmon+4, "B", 0x10),
            (syms+24*fini+4, "B", 0x20), (sec[".gnu.version"][0]+2*fini, "H", 1),
            (strong, "H", 2)]:
        bad = bytearray(data)
        struct.pack_into("<"+fmt, bad, pos, value)
        Path("bad.so").write_bytes(bad)
        run(ref, "--compare-unwind", "other", *options, "--against", "bad.so",
            failure="uncaught exception")
        run(ref, "-o", "invalid", *options[:-1], "bad.so", failure="uncaught exception")
        require(not Path("invalid").exists(), ("accepted damaged provider", pos, value))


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
            run(ref, "--compare-unwind", "other", *args)
            native = Path("native") / lib
            binding = ["-Wl,-Bsymbolic"] if i else []
            run("g++", driver, "-shared", "-Wl,-soname,"+lib.name, "-o", native,
                *binding, "library.o")
            run(ref, "--compare-unwind", native, *options)
            if not i:
                run(ref, "--compare-unwind", native, "-Bsymbolic", *options, failure="uncaught exception")
            run("g++", driver, "-pie", "-Wl,-rpath,$ORIGIN/native", "-o", "control", "client.o", native)
            execute(Path("control"), [1, 42])
            check_provider(ref, "control", args, native, [1, 42])
            if not i:
                # The native CRT adds weak imports. They require the
                # recognized init and fini code, even in a non-TLS DSO.
                image = native.read_bytes()
                for name in (".init", ".fini"):
                    bad = bytearray(image)
                    bad[sections(image)[name][0]] ^= 1
                    Path("bad-crt.so").write_bytes(bad)
                    run(ref, "--compare-unwind", "control", *args, "--against", "bad-crt.so",
                        failure="different library callback sequence")
        if not i:
            changed = bytearray(lib.read_bytes())
            sec = sections(changed)
            row = next(p for p, _, k, idx, _ in rela_entries(changed, sec, ".rela.dyn")
                       if k == 1 and symbol_name(changed, sec, idx, True) == b"__gxx_personality_v0")
            changed[row+12] ^= 1
            Path("bad.so").write_bytes(changed)
            run(ref, "--check", "bad.so", *options, failure="uncaught exception")
            run(ref, "--compare-unwind", "bad.so", *options, failure="uncaught exception")
            # Keep the same SONAME, hash and version. A data row cannot
            # satisfy the advertised external personality function.
            changed = bytearray(lib.read_bytes())
            idx, = struct.unpack_from("<I", changed, row+12)
            changed[sec[".dynsym"][0]+24*idx+4] = 0x11
            Path("bad.so").write_bytes(changed)
            run(ref, "--check", client, *args[:-1], "bad.so", failure="uncaught exception")
            run(ref, "--repair", lib, "-o", "again.so", *options)
            require(Path("again.so").read_bytes() == lib.read_bytes(), "language repair mismatch")


TLS_LIB = """
extern "C" { __thread int shared_value = 11; }
static int completed;
struct Ticket {
    int id;
    explicit Ticket(int n) : id(n) { if (n < 0) throw n; }
    ~Ticket() { completed += id; }
};
extern "C" int touch(int n) {
    try {
        thread_local Ticket ticket(n);
        return ticket.id + ++shared_value;
    } catch (int) { throw; }
}
extern "C" int total() { return completed; }
"""

TLS_CLIENT = """
#include <pthread.h>
extern "C" { extern __thread int shared_value; int touch(int); int total(); }
static void *worker(void *p) {
    try { touch(-7); return nullptr; }
    catch (int x) { if (x != -7 || shared_value != 11) return nullptr; }
    return touch(5) == 17 && touch(8) == 18 && shared_value == 13 ? p : nullptr;
}
int main() {
    if (shared_value != 11 || touch(7) != 19) return 1;
    pthread_t t;
    int a;
    void *out;
    if (pthread_create(&t, nullptr, worker, &a) || pthread_join(t, &out) || out != &a) return 2;
    return total() == 5 && shared_value == 12 && touch(9) == 20 ? 42 : 3;
}
"""


def tls(ref, cc, drivers):
    compile_cpp(cc, "tls-client.o", TLS_CLIENT, "-fPIE")
    compile_cpp(cc, "tickets.o", TLS_LIB, "-fPIC", "-ffunction-sections", "-fdata-sections")
    lib = Path("tickets.so")
    library = ["-shared", "-soname", lib, "tickets.o"]
    link(ref, lib, library)
    run(ref, "--compare-unwind", lib, *library)
    client = Path("tls-client")
    options = ["-rpath", "$ORIGIN", *ARGS, "tls-client.o", "--as-needed", lib]
    link(ref, client, options)
    execute(client, [42])
    for flag in drivers:
        run("g++", flag, "-pie", "-pthread", "-Wl,-rpath,$ORIGIN", "-o", "other", "tls-client.o", lib)
        execute(Path("other"), [42])
        native = Path("native") / lib
        run("g++", flag, "-shared", "-Wl,-soname,"+lib.name, "-o", native, "tickets.o")
        for mode in ["--compare-tls", "--compare-unwind"]:
            run(ref, mode, native, *library)
        run("g++", flag, "-pie", "-pthread", "-Wl,-rpath,$ORIGIN/native", "-o", "control",
            "tls-client.o", native)
        execute(Path("control"), [42])
        run(ref, "--compare-unwind", "other", *options)
        check_provider(ref, "control", options, native, [42])
    data = lib.read_bytes()
    sec = sections(data)
    rows = list(rela_entries(data, sec, ".rela.dyn"))
    [(module, site)] = [(p, addr) for p, addr, k, idx, _ in rows if k == 16 and not idx]
    [personality] = [idx for _, _, k, idx, _ in rows if k == 1 and
                     symbol_name(data, sec, idx, True) == b"__gxx_personality_v0"]
    [value] = [idx for _, _, k, idx, _ in rows if k == 16 and
               symbol_name(data, sec, idx, True) == b"shared_value"]
    for p in [sec[".dynsym"][0]+24*value+i for i in (8, 16)]:
        bad = bytearray(data)
        bad[p] ^= 1
        Path("bad.so").write_bytes(bad)
        run(ref, "--compare-tls", "bad.so", *library, failure="different public TLS definitions")
    for p in [module+16, at(data, site+8)+7, sec[".gnu.version"][0]+2*personality,
              sec[".dynsym"][0]+24*personality+4]:
        bad = bytearray(data)
        bad[p] ^= 1
        Path("bad.so").write_bytes(bad)
        run(ref, "--check", client, *options[:-1], "bad.so", failure="uncaught exception")
        run(ref, "--compare-unwind", "bad.so", *library, failure="uncaught exception")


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
        inspect_both(ref, lib, args, NAMES[::-1 if i else 1], compare=cc == "g++" and not i)
        # Resolve Rust imports in the DSO against the selected std.
        # The executable itself imports only the library's entry point.
        client = Path(f"mixed-client-{i}")
        opts = ["-rpath", "$ORIGIN", *ARGS, "--rust-std", runtime, "main.o", "--as-needed", lib]
        link(ref, client, opts)
        require(lib.name in needed(client) and runtime.name not in needed(client), needed(client))
        execute(client, [42])
        run(ref, "-o", "invalid", *ARGS, "main.o", lib, failure="uncaught exception")
        require(not Path("invalid").exists(), "accepted Rust dependency without an ABI")
        for flag in drivers:
            run("gcc", flag, "-o", "caller", "-Wl,-rpath,$ORIGIN", "main.o", lib)
            execute(Path("caller"), [42])
            run(ref, "--compare-unwind", "caller", *opts)
            native = Path("native") / lib
            run("g++", flag, "-shared", "-Wl,-soname,"+lib.name, "-o", native,
                "-Wl,-rpath,"+str(libdir), *files, runtime, "-lgcc_s", "-pthread")
            run(ref, "--compare-unwind", native, *args)
            run("gcc", flag, "-o", "other", "-Wl,-rpath,$ORIGIN/native", "main.o", native)
            execute(Path("other"), [42])
            check_provider(ref, "other", opts, native, [42])
            if not i and cc == "g++":
                corrupt_crt(ref, native, opts)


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
            Path("native").mkdir()
            cpp(ref, cc, drivers)
            tls(ref, cc, drivers)
            rust(ref, cc, drivers)
    print("Shared C++ catches, TLS retry and destruction, cross-DSO RTTI, Rust panics and cleanup passed")


if __name__ == "__main__":
    main()
