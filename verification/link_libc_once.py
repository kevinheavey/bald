"""Retry a shared C++ local static after a worker unwinds through its initializer."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import subprocess
import tempfile

from link_dynamic import sections
from link_dynamic_objects import link
from link_dynamic_tls_compare import evidence
from link_libc import ARGS
from link_reference_tools import require, run


HEADER = """
#include <exception>
extern "C" int once(int);
extern "C" int state();
extern "C" int attempts();
"""
LOCAL = """
#include <unistd.h>
static int count;
static __thread int trace;
extern "C" int state() { return trace; }
extern "C" int attempts() { return count; }
static void record() {
    trace = 10 * trace + std::uncaught_exceptions();
}
struct Inner { ~Inner() { record(); } };
struct Outer {
    ~Outer() {
        record();
        if (std::uncaught_exceptions()) {
            try {
                Inner drop;
                throw 'x';
            } catch (char) {
                record();
            }
        }
    }
};
struct Ticket {
    int value;
    explicit Ticket(int fail) : value(42) {
        ++count;
        Outer cleanup;
        if (fail) throw fail;
    }
    ~Ticket() { write(1, "D", 1); }
};
extern "C" int once(int fail) {
    static Ticket ticket(fail);
    return ticket.value;
}
"""
CLIENT = """
#include <pthread.h>
static void *visit(void *p) {
    if (state() || std::uncaught_exceptions()) return nullptr;
    int request = *static_cast<int *>(p);
    try {
        int value = once(request);
        return request == 2 && value == 42 && !state() ? p : nullptr;
    } catch (int code) {
        return request == 1 && code == 1 && state() == 121 &&
               !std::uncaught_exceptions() ? p : nullptr;
    } catch (...) { return nullptr; }
}
static bool worker(int request) {
    pthread_t thread;
    void *result;
    return !pthread_create(&thread, nullptr, visit, &request) &&
           !pthread_join(thread, &result) && result == &request;
}
int main() {
    if (!worker(1) || state() || attempts() != 1) return 1;
    if (once(0) != 42 || state() || attempts() != 2) return 2;
    return worker(2) && attempts() == 2 && !state() ? 42 : 3;
}
"""


def execute(path):
    for env in [{}, {"LD_BIND_NOW": "1"}, {"LD_BIND_NOT": "1"}]:
        p = subprocess.run([path.resolve()], capture_output=True, env=env, timeout=10)
        require((p.returncode, p.stdout, p.stderr) == (42, b"D", b""), (path, env, p))


def compile_pair(first, second, flags):
    for cc, code, name in [(first, LOCAL, "local.o"), (second, CLIENT, "client.o")]:
        run(cc, "-x", "c++", "-std=c++17", "-fPIE", "-O2", "-ffunction-sections",
            "-fdata-sections", *flags, "-c", "-", "-o", name, source=HEADER+code)
    return ["local.o", "client.o"]


def inspect(ref, path, opts, kind):
    data = path.read_bytes()
    syms, rows = evidence(data)
    listing = run("readelf", "-Wr", path)
    counter = b"_ZSt19uncaught_exceptionsv"
    symbols = {b"__cxa_guard_"+op: "CXXABI_1.3" for op in [b"acquire", b"abort", b"release"]}
    symbols[counter] = "GLIBCXX_3.4.22"
    # GCC 14 can emit a call on the exceptional exit from a noexcept
    # destructor. Clang uses a private helper instead.
    if "__cxa_call_terminate" in run("nm", "-u", "local.o").split():
        symbols[b"__cxa_call_terminate"] = "CXXABI_1.3.15"
    for name, version in symbols.items():
        require((name, kind) in rows and name.decode()+"@"+version+" " in listing, (name, rows))
    # Abort and release have the same signature and version. Exchanging
    # them would publish an object whose construction had thrown.
    abort = b"__cxa_guard_abort"
    release = b"__cxa_guard_release"
    changed = bytearray(data)
    for dest, source in [(abort, release), (release, abort)]:
        struct.pack_into("<I", changed, rows[dest, kind][0]+12, syms[source][0])
    Path("bad").write_bytes(changed)
    run(ref, "--compare-unwind", "bad", *opts, failure="uncaught exception")
    version = sections(data)[".gnu.version"][0]
    other = version + 2*syms[abort][0]
    for name in [counter, b"__cxa_call_terminate"]:
        if name in symbols:
            start = version + 2*syms[name][0]
            changed = bytearray(data)
            changed[start:start+2] = data[other:other+2]
            Path("bad").write_bytes(changed)
            run(ref, "--check", "bad", *opts, failure="uncaught exception")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--clang", default="clang")
    args = parser.parse_args()
    ref = args.ref.resolve()
    bald = args.bald.resolve() if args.bald else None
    with tempfile.TemporaryDirectory() as root, chdir(root):
        if bald:
            Path("bin").mkdir()
            Path("bin/ld").symlink_to(bald)
        for a, b, flag, kind in [("g++", args.clang, "-fplt", 7), (args.clang, "g++", "-fno-plt", 6)]:
            files = compile_pair(a, b, [flag])
            opts = ["--gc-sections", *ARGS, *files]
            out = Path(f"once-{kind}")
            link(ref, out, opts)
            execute(out)
            inspect(ref, out, opts, kind)
            packed = out.with_suffix(".packed")
            link(ref, packed, ["-z", "now", "-z", "pack-relative-relocs", *opts])
            execute(packed)
            for driver in ["-fuse-ld=bfd"] + (["-B./bin/"] if bald else []):
                run("g++", driver, "-pie", "-pthread", "-Wl,--gc-sections", *files, "-o", "other")
                execute(Path("other"))
                run(ref, "--compare-unwind", "other", *opts)
    print("Checked shared guard abort, retry, nested TLS exception counts and single destruction")


if __name__ == "__main__":
    main()
