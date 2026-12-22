"""Exercise rustc rlibs and staticlibs as indexed inputs to a glibc PIE."""

import argparse
from contextlib import chdir
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

from link_dynamic import damaged, sections
from link_dynamic_needed import needed
from link_dynamic_objects import link
from link_libc import ARGS
from link_libc_rust_objects import RELAY, SOURCE, execute, inspect
from link_libc_throw import execute as status
from link_reference_tls import tls_header
from link_reference_tools import rela_entries, require, run, symbol_name


THREAD = """
use std::cell::Cell;
thread_local! { static COUNT: Cell<i32> = const { Cell::new(39) }; }
#[unsafe(no_mangle)]
pub extern "C" fn bump(n: i32) -> i32 {
    COUNT.set(COUNT.get().wrapping_add(n));
    COUNT.get()
}
"""
CLIENT = """
#include <pthread.h>
extern int bump(int);
static void *worker(void *x) { return bump(4) == 43 ? x : 0; }
int main(void) {
    if (bump(2) != 41) return 1;
    pthread_t t;
    void *out;
    if (pthread_create(&t, 0, worker, &out) || pthread_join(t, &out) || out != &out) return 2;
    return bump(1);
}
"""
RUST = ["--edition=2024", "-Copt-level=2"]


def standalone(ref, cc, drivers, rustc):
    run(rustc, *RUST, "-Crelocation-model=pic", "--crate-name", "state",
        "--crate-type=staticlib", "-", "-o", "state.a", source=THREAD)
    run(cc, "-c", "-O2", "-fPIE", "-x", "c", "-", "-o", "client.o", source=CLIENT)
    require(len(run("ar", "t", "state.a").splitlines()) > 2, "expected bundled library members")
    args = ["--gc-sections", *ARGS, "client.o", "state.a"]
    out = Path("standalone")
    link(ref, out, args)
    status(out, [42])
    require(needed(out) == ["libc.so.6"], needed(out))
    data = out.read_bytes()
    _, off, size, mem, _ = tls_header(data)
    require(size == mem == 4 and struct.unpack_from("<I", data, off) == (39,), "extra TLS")
    damaged(ref, out, args, ".tdata", 1, "uncaught exception")
    early = [*ARGS, "state.a", "client.o"]
    run(ref, "-o", "early", *early, failure="uncaught exception")
    for mode in ["-o", "--check"]:
        run(ref, "--flavor", "ld.lld", mode, "lld", *early)
    status(Path("lld"), [42])
    for driver in drivers:
        run("gcc", driver, "-pie", "-pthread", "-Wl,--gc-sections", "client.o", "state.a",
            "-o", "other")
        status(Path("other"), [42])
        run(ref, "--compare-unwind", "other", *args)


def panics(ref, cc, drivers, rustc, runtime):
    flags = [*RUST, "-Cprefer-dynamic", "-Cpanic=unwind", "-Crelocation-model=pie"]
    run(rustc, *flags, "--crate-name", "driver", "--emit=obj", SOURCE, "-o", "driver.o")
    run(cc, "-c", "-O2", "-fPIE", "-fexceptions", "-x", "c", "-", "-o", "relay.o", source=RELAY)
    for kind, name in [("rlib", "callee.rlib"), ("staticlib", "callee.a")]:
        run(rustc, *flags, "--crate-name", "callee", "--cfg", "callee", "--crate-type", kind,
            SOURCE, "-o", name)
        inputs = ["driver.o", "relay.o", name]
        args = ["-rpath", runtime.parent, *ARGS, "--rust-std", runtime, *inputs]
        path = Path(kind)
        link(ref, path, args)
        execute(path)
        inspect(ref, path, args, False, kind == "rlib")
        require(runtime.name in needed(path), "missing Rust panic runtime")
        # Supply std before the archive, as in the reference invocation.
        for option in drivers:
            run("gcc", option, "-pie", "-Wl,-rpath,"+str(runtime.parent), "-o", "other",
                "-Wl,--no-as-needed", runtime, *inputs, "-lgcc_s")
            execute(Path("other"))
            run(ref, "--compare-unwind", "other", *args)
        if kind == "rlib":
            require("lib.rmeta" in run("ar", "t", name), "expected Rust metadata")
            image = bytearray(Path(name).read_bytes())
            offset, = struct.unpack_from(">I", image, 72)
            struct.pack_into(">I", image, 72, offset + 60)
            Path("bad.rlib").write_bytes(image)
            run(ref, "-o", "bad", *args[:-1], "bad.rlib", failure="archive index mismatch")
            Path("bad.rlib").write_bytes(image[:-1])
            run(ref, "-o", "bad", *args[:-1], "bad.rlib", failure="truncated archive")
            require(not Path("bad").exists(), "published with invalid member")


def preempt(path):
    for mode in [{}, {"LD_BIND_NOW": "1"}, {"LD_BIND_NOT": "1"}]:
        env = {"LD_PRELOAD": str(Path("supply.so").resolve()), **mode}
        p = subprocess.run([path.resolve()], env=env, capture_output=True, timeout=10)
        require((p.returncode, p.stdout, p.stderr) == (24, b"", b""), (path, p))


def chain(ref, cc, drivers):
    # Archive alone supplies main. It needs a later member which in
    # turn needs an earlier one. A weak call cannot pull the fourth.
    sources = [
        "int answer(void) { return 42; }",
        """extern int next(void), poison(void) __attribute__((weak));
           int main(void) { return poison ? poison() : next(); }""",
        "extern int answer(void); int next(void) { return answer(); }",
        "extern int unresolved(void); int poison(void) { return unresolved(); }",
    ]
    objects = []
    for i, code in enumerate(sources):
        name = f"long-archive-member-{i}.o"
        run(cc, "-O2", "-c", "-fPIE", "-x", "c", "-", "-o", name, source=code)
        objects.append(name)
    run("ar", "rcs", "start.a", *objects)
    link(ref, "chain", [*ARGS, "start.a"])
    status(Path("chain"), [42])
    run(cc, "-O2", "-fPIC", "-shared", "-x", "c", "-", "-o", "supply.so",
        source="int poison(void) {return 24;}")
    preempt(Path("chain"))
    for driver in drivers:
        run("gcc", driver, "-pie", "start.a", "-o", "native")
        status(Path("native"), [42])
        preempt(Path("native"))
        run(ref, "--compare-unwind", "native", *ARGS, "start.a")
        data = bytearray(Path("native").read_bytes())
        sec = sections(data)
        rows = list(rela_entries(data, sec, ".rela.dyn"))
        [guard] = [p for p, _, kind, i, _ in rows if kind == 6 and
                   symbol_name(data, sec, i, True) == b"poison"]
        [start] = [i for _, _, kind, i, _ in rows if kind == 6 and
                   symbol_name(data, sec, i, True) == b"__libc_start_main"]
        struct.pack_into("<I", data, guard+12, start)
        Path("changed").write_bytes(data)
        run(ref, "--compare-unwind", "changed", *ARGS, "start.a", failure="changed runtime control transfer")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--clang", default=shutil.which("clang-22") or "clang")
    args = parser.parse_args()
    ref = args.ref.resolve()
    bald = args.bald.resolve() if args.bald else None
    rustc = Path(run("rustc", "--print", "sysroot").strip()) / "bin" / "rustc"
    [runtime] = Path(run("rustc", "--print", "target-libdir").strip()).glob("libstd-*.so")
    for cc in ["gcc", args.clang]:
        with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
            drivers = ["-fuse-ld=bfd"]
            if bald:
                Path("bin").mkdir()
                Path("bin/ld").symlink_to(bald)
                drivers.append("-B./bin/")
            chain(ref, cc, drivers)
            standalone(ref, cc, drivers, rustc)
            panics(ref, cc, drivers, rustc, runtime)
    print("Indexed Rust libraries passed positional selection, TLS and cross-language unwind checks")


if __name__ == "__main__":
    main()
