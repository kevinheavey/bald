"""Glibc stack protection and fortified calls alongside TLS and C++ unwinding."""

import argparse
from contextlib import chdir
from pathlib import Path
import re
import tempfile

from link_dynamic import sections
from link_dynamic_exceptions import compile_cpp
from link_dynamic_objects import link
from link_dynamic_tls_compare import evidence
from link_dynamic_tls_indirect import build
from link_libc import ARGS, exercise
from link_libc_throw import execute
from link_reference_tools import rela_entries, require, run, symbol_name


FLAGS = ["-D_FORTIFY_SOURCE=3", "-fstack-protector-strong", "-fcf-protection=full"]
GUARD = b"__stack_chk_fail"
FORMATS = {b"__snprintf_chk", b"__vsnprintf_chk"}
LIB = """
#include <stdio.h>
#include <string.h>
__thread volatile int state = 37;
int matching(const char *src, unsigned n) {
    char copy[32], out[32];
    memcpy(copy, src, n);
    int written = snprintf(out, sizeof out, "%s:%d", copy, state);
    return written == 5 && out[0] == src[0] ? state + written : 4;
}
"""
MEMORY = """
#include <stdio.h>
#include <string.h>
static __thread char scratch[32];
__attribute__((noinline)) int fetch(unsigned n) {
    memset(scratch, 'z', n);
    memmove(scratch + 1, scratch, n);
    return printf("%.*s", (int)n, scratch + 1) == 4 && scratch[n] == 'z';
}
int main(int n, char **v) { return n > 8 ? 1 : 41 + fetch(n+2); }
"""
CLIENT = """
#include <pthread.h>
extern __thread volatile int state;
extern int matching(const char *, unsigned);
static void *worker(void *p) {
    if (matching("ok", 3) != 42) return 0;
    state = 38;
    return matching("ok", 3) == 43 ? p : 0;
}
int main(void) {
    pthread_t t;
    void *out;
    state = 39;
    if (pthread_create(&t, 0, worker, &out) || pthread_join(t, &out) || out != &out) return 2;
    return matching("hi", 3) - 2;
}
"""
THROW = """
#include <stdio.h>
__thread volatile int cleanup = 2;
struct Guard { ~Guard() { ++cleanup; } };
extern "C" int guarded(int n) {
    char buf[32];
    Guard g;
    // Some glibc headers leave the C++ Clang call unfortified. Use
    // the same checked builtin as the level 3 wrapper in this fixture.
    if (__builtin___snprintf_chk(buf, sizeof buf, 2, sizeof buf, "code:%d", n) < 1) return 1;
    if (n > 1) throw n + 37;
    return buf[0] == 'c' ? 38 : 2;
}
"""
CATCH = """
extern "C" int guarded(int);
extern __thread volatile int cleanup;
int main(int argc, char**) {
    try { int r = guarded(argc); return r + cleanup; }
    catch (int code) { return code + cleanup; }
}
"""


def expected_calls(obj):
    # Clang's stack protector can generate a PLT call with -fno-plt.
    # Derive the expected dynamic slots from each actual input field.
    data = Path(obj).read_bytes()
    sec = sections(data)
    return {(symbol_name(data, sec, i, False), 7 if k == 4 else 6)
            for name in sec if name.startswith(".rela.text")
            for _, _, k, i, _ in rela_entries(data, sec, name) if k in (4, 9, 41, 42)}


def inspect(ref, path, args, kind, copy):
    run(ref, "--compare-unwind", path, *args)
    data = path.read_bytes()
    sec = sections(data)
    syms, rows = evidence(data)
    [format_name] = syms.keys() & FORMATS
    imports = [format_name, GUARD] + ([b"__memcpy_chk"] if copy else [])
    names = run("readelf", "--dyn-syms", "-W", path)
    calls = expected_calls(args[-1])
    require((format_name, kind) in calls, (path, calls))
    for name in imports:
        version = "GLIBC_2.4" if name == GUARD else "GLIBC_2.3.4"
        source = {k for n, k in calls if n == name}
        actual = {k for n, k in rows if n == name}
        require(source and source == actual and name.decode()+"@"+version+" " in names,
                (path, name, source, actual))

    # Assign a different, already present glibc version to the guard call.
    pos = sec[".gnu.version"][0]
    i, j = [pos + 2*syms[k][0] for k in [GUARD, format_name]]
    require(data[i:i+2] != data[j:j+2], "expected distinct versions")
    changed = bytearray(data)
    changed[i:i+2] = data[j:j+2]
    Path("changed").write_bytes(changed)
    run(ref, "--compare-unwind", "changed", *args, failure="changed runtime control transfer")

    # Both the saved guard and the check on return use the TCB,
    # even if the application's own TLS accesses are relaxed.
    text, length = sec[".text"]
    pattern = rb"\x64[\x48\x4c][\x8b\x2b].\x25\x28\0\0\0"
    sites = [text+m.start() for m in re.finditer(pattern, data[text:text+length], re.S)]
    require(len(sites) >= 2, (path, sites))
    for site in [sites[0], sites[-1]]:
        changed = bytearray(data)
        changed[site+5] ^= 1
        Path("changed").write_bytes(changed)
        run(ref, "--compare-unwind", "changed", *args, failure="different ")


def memory(ref, cc, drivers):
    build(cc, "memory.o", ["-fPIE", *FLAGS], MEMORY)
    calls = {name for name, _ in expected_calls("memory.o") if name.endswith(b"_chk")}
    require(calls & {b"__printf_chk", b"__vprintf_chk"}, calls)
    if cc == "gcc":
        require({b"__memmove_chk", b"__memset_chk"} <= calls, calls)
    opts = [*ARGS, "memory.o"]
    out = Path("memory")
    link(ref, out, opts)
    for driver in [None, *drivers]:
        if driver:
            out = Path("other")
            run("gcc", driver, "-pie", "memory.o", "unmarked.o", "-o", out)
        exercise(out, b"zzzz")
        names = run("readelf", "--dyn-syms", "-W", out)
        require(all(name.decode()+"@GLIBC_2.3.4 " in names for name in calls), names)
        run(ref, "--compare-unwind", out, *opts)


def shared(ref, cc, drivers, flags, kind):
    build(cc, "lib.o", flags, LIB)
    build(cc, "client.o", ["-fPIE", *flags], CLIENT)
    lib = Path(f"guard-{kind}.so")
    opts = ["-shared", "-soname", lib, "lib.o"]
    link(ref, lib, opts)
    inspect(ref, lib, opts, kind, True)
    client = Path(f"client-{kind}")
    args = ["-rpath", "$ORIGIN", *ARGS, "client.o", lib]
    link(ref, client, args)
    execute(client, [42])
    native = Path("native") / lib
    for driver in drivers:
        # The library has no synthesized startup objects. A native crt
        # without IBT would remove the property shared by the inputs.
        run("gcc", driver, "-nostartfiles", "-shared", "-Wl,-soname,"+lib.name,
            "lib.o", "-o", native)
        inspect(ref, native, opts, kind, True)
        run("gcc", driver, "-pie", "-pthread", "-Wl,-rpath,$ORIGIN/native", "client.o", native,
            "unmarked.o", "-o", "control")
        execute(Path("control"), [42])
        for mode in ["--compare-tls", "--compare-unwind"]:
            run(ref, mode, "control", *args, "--against", native)


def exceptions(ref, cc, drivers, flags, kind):
    inputs = ["main.o", "guard.o"]
    compile_cpp(cc, inputs[0], CATCH, "-fPIE", *flags)
    compile_cpp(cc, inputs[1], THROW, "-fPIC", "-ffunction-sections", "-fdata-sections", *flags)
    opts = ["--gc-sections", "-z", "pack-relative-relocs", *ARGS, *inputs]
    out = Path(f"exception-{kind}")
    link(ref, out, opts)
    execute(out, [41, 42])
    inspect(ref, out, opts, kind, False)
    for driver in drivers:
        run("g++", driver, "-pie", "-Wl,--gc-sections,-z,pack-relative-relocs",
            *inputs, "unmarked.o", "-o", "other")
        execute(Path("other"), [41, 42])
        inspect(ref, Path("other"), opts, kind, False)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--clang", default="clang")
    args = parser.parse_args()
    ref = args.ref.resolve()
    bald = args.bald.resolve() if args.bald else None
    for cc in ["gcc", args.clang]:
        with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
            Path("native").mkdir()
            drivers = ["-fuse-ld=bfd"]
            if bald:
                Path("bin").mkdir()
                Path("bin/ld").symlink_to(bald)
                drivers.append("-B./bin/")
            # Model the unmarked glibc entry even when all system CRT objects
            # request IBT. Keep the protected library inputs unchanged.
            build("gcc", "unmarked.o", ["-fcf-protection=none"], "")
            memory(ref, cc, drivers)
            for kind, option in [(7, "-fplt"), (6, "-fno-plt")]:
                flags = [*FLAGS, option]
                shared(ref, cc, drivers, flags, kind)
                exceptions(ref, "g++" if cc == "gcc" else cc, drivers, flags, kind)
    print("Stack guard bytes, fortified imports, TLS isolation and C++ exception checks passed")


if __name__ == "__main__":
    main()
