"""Load one library's TLS and functions through a glibc PIE and a second DSO."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import sys
import tempfile

from link_dynamic import sections
from link_dynamic_needed import needed
from link_dynamic_objects import link
from link_dynamic_tls_indirect import build
from link_libc import ARGS, INTERP, exercise
from link_libc_tls_imports import build as program
from link_reference_tls import tls_header
from link_reference_frame_audit import without_sections
from link_reference_tools import at, rela_entries, require, run, symbol_name


# The DSO supplying gd_x is retained through a function alone. The IE
# reference to extra comes from a leaf earlier or later on the link line.
CALLER = """
extern __thread int extra;
extern int *gd_x(void);
int answer(void) { return *gd_x() + extra; }
"""

VARS = "__thread int x = 37; __thread int y __attribute__((aligned(64)));"


def damage(ref, lib):
    data = lib.read_bytes()
    sec = sections(data)
    header, _, _, length, _ = tls_header(data)
    start, size = sec[".dynsym"]
    ids = {symbol_name(data, sec, i, True): i for i in range(1, size//24)}
    x = start+24*ids[b"x"]
    call = start+24*ids[b"gd_x"]
    helper = sec[".gnu.version"][0]+2*ids[b"__tls_get_addr"]
    rows = {kind: p for p, _, kind, i, _ in rela_entries(data, sec, ".rela.dyn") if i == ids[b"x"]}
    tls = struct.unpack_from("<Q", data, header+16)[0]
    for pos, fmt, value in [
            (header+4, "I", 6), (header+48, "Q", 3), (x+16, "Q", 0),
            (x+16, "Q", length+1), (x+8, "Q", length-1), (x+5, "B", 3),
            (call+8, "Q", tls), (call+16, "Q", 1 << 40), (helper, "H", 1),
            (rows[17]+12, "I", ids[b"y"]), (rows[16]+16, "Q", 1),
            (rows[36], "Q", tls), (rows[36], "Q", struct.unpack_from("<Q", data, rows[16])[0])]:
        bad = bytearray(data)
        struct.pack_into("<"+fmt, bad, pos, value)
        Path("bad.so").write_bytes(bad)
        run(ref, "-o", "invalid", *ARGS, "main.o", "local.o", "bad.so", failure="uncaught exception")
        require(not Path("invalid").exists(), ("accepted damaged library", pos, value))


def clients(ref, tools, tag):
    for i, order in enumerate([["vars.so", "extra.so"], ["extra.so", "vars.so"]]):
        opts = ["-rpath", "$ORIGIN", "-shared", "-soname", "client.so", "--as-needed", "caller.o", *order]
        for tool in tools:
            out = Path(f"client-{tag}-{i}-{Path(tool).name}.so").resolve()
            frames = [] if tool == ref else ["--eh-frame-hdr"]
            run(tool, "-o", out, *frames, *opts)
            run(ref, "--compare-tls", out, *opts)
            run(ref, "--compare-unwind", out, *opts)
            if tool == ref:
                run(ref, "--check", out, *opts)
            require(needed(out) == order, ("lost, repeated or reordered provider", tool, needed(out)))
            code = "import ctypes, sys; print(ctypes.CDLL(sys.argv[1]).answer())"
            result = run("env", "-u", "LD_LIBRARY_PATH", sys.executable, "-c", code, out)
            require(int(result) == 42, (tool, result))


def compare(ref, tools, tag):
    # Independent layouts can still reach the same provider object.
    options = ["-shared", "-soname", "reader.so", "-z", "now", "reader.o", "vars.so"]
    for tool in tools:
        out = Path(f"reader-{tag}-{Path(tool).name}.so")
        frames = [] if tool == ref else ["--eh-frame-hdr"]
        run(tool, "-o", out, *frames, *options)
        run(ref, "--compare-tls", out, *options)
        run(ref, "--compare-unwind", out, *options)


def trampoline(ref, data, opts):
    sec = sections(data)
    p, n = sec[".dynamic"]
    tags = {struct.unpack_from("<Q", data, i)[0]: i for i in range(p, p+n, 16)}
    code, slot = tags[0x6ffffef6], tags[0x6ffffef7]

    def word(pos):
        return struct.unpack_from("<Q", data, pos)[0]

    stub = at(data, word(code+8))
    got = at(data, word(slot+8))
    link_map = at(data, word(tags[3]+8)+8)
    require(data[stub:stub+6] == bytes.fromhex("f30f1efaff35"), "expected GNU trampoline")
    for pos in [code+8, slot+8, stub, stub+6, stub+10, stub+12, got, link_map, link_map+8]:
        bad = without_sections(data)
        bad[pos] ^= 1
        Path("bad.so").write_bytes(bad)
        run(ref, "--compare-tls", "bad.so", *opts, failure="incompatible runtime image")
        run(ref, "-o", "invalid", *ARGS, "zero-main.o", "bad.so", failure="uncaught exception")
    # A matching tag and jump must not commandeer a PLT or TLSDESC word.
    [(_, target, _, _, _)] = list(rela_entries(data, sec, ".rela.plt"))
    for alias in [word(tags[3]+8)+8, target, target+8]:
        bad = without_sections(data)
        struct.pack_into("<Q", bad, slot+8, alias)
        struct.pack_into("<i", bad, stub+12, alias-(word(code+8)+16))
        Path("bad.so").write_bytes(bad)
        run(ref, "--compare-tls", "bad.so", *opts, failure="incompatible runtime image")
    # Dropping either tag alone must also fail, even with undamaged code.
    for tag in [code, slot]:
        bad = without_sections(data)
        struct.pack_into("<Q", bad, tag, 24)  # DT_BIND_NOW
        Path("bad.so").write_bytes(bad)
        run(ref, "--compare-unwind", "bad.so", *opts, failure="incompatible runtime image")
    # PLT0 and the descriptor trampoline share the first indexed FDE.
    hdr = sec[".eh_frame_hdr"][0]
    fde = hdr + struct.unpack_from("<i", data, hdr+16)[0]
    require(struct.unpack_from("<I", data, fde+12)[0] == 32, "expected two PLT entries")
    bad = without_sections(data)
    struct.pack_into("<I", bad, fde+12, 16)
    Path("bad.so").write_bytes(bad)
    run(ref, "--compare-unwind", "bad.so", *opts, failure="uncaught exception")


def zero_tail(ref, tools):
    # All storage is zero-filled. Both code paths work without the GD helper.
    build("gcc", "zero-main.o", ["-fPIE"], """
extern __thread int z;
extern int *where(void);
int main(void) {
    if (&z != where() || z) return 1;
    *where() = 42;
    return z;
}
""")
    for name, flag in [("ie", "-ftls-model=initial-exec"), ("desc", "-mtls-dialect=gnu2")]:
        build("gcc", "zero.o", [flag], "__thread int z; int *where(void) { return &z; }")
        lib = Path(name+".so")
        opts = ["-shared", "-soname", lib, "zero.o"]
        link(ref, lib, opts)
        require(not needed(lib) and tls_header(lib.read_bytes())[2:4] == (0, 4), "expected zero template")
        out = Path("zero-"+name)
        args = ["-rpath", "$ORIGIN", *ARGS, "zero-main.o"]
        link(ref, out, [*args, lib])
        exercise(out, b"")
        for tool in tools[1:]:
            folder = Path(Path(tool).name)
            folder.mkdir(exist_ok=True)
            other = folder / lib
            run(tool, "--eh-frame-hdr", "-o", other, *opts)
            if name == "desc" and tool == "ld.bfd":
                trampoline(ref, other.read_bytes(), opts)
            other.write_bytes(without_sections(other.read_bytes()))
            run(ref, "--compare-tls", other, *opts)
            run(ref, "--compare-unwind", other, *opts)
            link(ref, folder / out, [*args, other])
            run(ref, "--compare-unwind", folder / out, *args, lib, "--against", other)
            exercise(folder / out, b"")


def callbacks(ref, bald):
    # Constructors run once in the loading thread. Threads created
    # later must still start with the original image of the module.
    build("gcc", "init.o", ["-ftls-model=initial-exec"], """
__thread int state = 1;
__attribute__((constructor(101))) static void start(void) { state += 6; }
__attribute__((constructor(102))) static void scale(void) { state *= 6; }
__attribute__((destructor)) static void stop(void) { if (state != 42) __builtin_trap(); }
int *read_state(void) { return &state; }
""")
    build("gcc", "startup.o", ["-fPIE"], """
#include <pthread.h>
extern __thread int state;
extern int *read_state(void);
static void *worker(void *p) {
    if (state != 1 || read_state() != &state) return 0;
    ++state;
    return p;
}
int main(void) {
    pthread_t t;
    void *out;
    if (state != 42 || read_state() != &state) return 1;
    if (pthread_create(&t, 0, worker, &t) || pthread_join(t, &out) || out != &t) return 2;
    return state;
}
""")
    opts = ["-rpath", "$ORIGIN", *ARGS, "startup.o"]
    for i, driver in enumerate(["-fuse-ld=bfd"] + (["-B./bin/"] if bald else [])):
        lib = Path("startup.so")
        run("gcc", driver, "-shared", "-Wl,-soname,startup.so,-z,pack-relative-relocs",
            "-o", lib, "init.o", "-Wl,--no-as-needed", "-lc")
        data = lib.read_bytes()
        sec = sections(data)
        require(".relr.dyn" in sec and sec[".init_array"][1] == 24, "expected packed callbacks")
        run("gcc", driver, "-pie", "-Wl,-rpath,$ORIGIN", "-pthread", "-o", "native-init",
            "startup.o", lib)
        lib.write_bytes(without_sections(data))
        app = Path(f"init-{i}")
        link(ref, app, [*opts, lib])
        exercise(app, b"")
        exercise(Path("native-init"), b"")
        run(ref, "--compare-unwind", "native-init", *opts, lib)
        # A packed relative addend lives in the callback word itself.
        for label in [".init_array", ".fini_array"]:
            start, length = sec[label]
            for p in range(start, start+length, 8):
                bad = without_sections(data)
                struct.pack_into("<Q", bad, p, 0)
                Path("bad.so").write_bytes(bad)
                run(ref, "-o", "invalid", *opts, "bad.so", failure="uncaught exception")
                require(not Path("invalid").exists(), ("accepted damaged callback", label, p))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--clang", default="clang")
    args = parser.parse_args()
    ref = args.ref.resolve()
    bald = args.bald.resolve() if args.bald else None
    tools = [ref, "ld.bfd"] + ([bald] if bald else [])
    with tempfile.TemporaryDirectory() as root, chdir(root):
        if bald:
            Path("bin").mkdir()
            Path("bin/ld").symlink_to(bald)
        callbacks(ref, bald)
        zero_tail(ref, tools)
        build("gcc", "vars.o", [], VARS)
        build("gcc", "caller.o", ["-ftls-model=initial-exec"], CALLER)
        build("gcc", "reader.o", ["-ftls-model=initial-exec"],
              "extern __thread int x, y; int total(void) { return x + y; }")
        build("gcc", "extra.o", [], "__thread int extra = 5;")
        link(ref, "extra.so", ["-shared", "-soname", "extra.so", "extra.o"])
        lib = Path("vars.so")
        for cc, indirect in [("gcc", False), (args.clang, True)]:
            # The program uses IE, ordinary calls and local-exec. Its
            # provider combines GD and TLSDESC in separate objects.
            program(cc, indirect)
            options = ["-shared", "-soname", lib, "-z", "relro", "-z", "now",
                       "vars.o", "general.o", "desc.o"]
            for tool in tools:
                tag = f"{Path(tool).name}-{Path(cc).name}"
                if tool == ref:
                    link(ref, lib, options)
                    damage(ref, lib)
                else:
                    run(tool, "--eh-frame-hdr", "-o", lib, *options, INTERP)
                run(ref, "--compare-tls", lib, *options)
                run(ref, "--compare-unwind", lib, *options)
                require(needed(lib) == [Path(INTERP).name], ("expected resolver dependency", tool))
                clients(ref, tools, tag)
                compare(ref, tools, tag)
                out = Path("main-"+tag)
                flags = ["-rpath", "$ORIGIN", "-z", "now" if indirect else "lazy", "-z", "relro"]
                inputs = [*flags, *ARGS, "local.o", "main.o", "--as-needed", lib]
                link(ref, out, inputs)
                require(needed(out) == ["libc.so.6", lib.name], ("repeated dependency", needed(out)))
                exercise(out, b"")
                for option in ["-fuse-ld=bfd"] + (["-B./bin/"] if bald else []):
                    run("gcc", option, "-pie", "-o", "other", "local.o", "main.o", lib,
                        "-pthread", "-Wl,-rpath,$ORIGIN")
                    run(ref, "--compare-unwind", "other", *inputs)
                    exercise(Path("other"), b"")
                lib.unlink()
    print("TLS and functions from the same DSO passed PIE startup, pthreads and ordered clients")


if __name__ == "__main__":
    main()
