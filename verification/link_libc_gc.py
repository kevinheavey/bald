"""Collect regular and TLS sections, individual FDEs and private language data."""

import argparse
from contextlib import chdir
from pathlib import Path
import re
import shutil
import struct
import tempfile

from link_dynamic import damaged, sections
from link_dynamic_needed import needed
from link_dynamic_objects import link
from link_libc import ARGS
from link_libc_throw import execute
from link_reference_tls import tls_header
from link_reference_tools import require, run


GC = ["--gc-sections"]
FLAGS = ["-O2", "-ffunction-sections", "-fdata-sections"]
DATA = """
__thread int used = 37;
__thread int unused = 12;
__thread int kept __attribute__((retain)) = 17;
__thread int zero;
__thread int unused_bss[21];
volatile int count;
__attribute__((constructor)) static void startup(void) { count = 5; }
int spare(void) { return unused + unused_bss[0]; }
"""
CALLER = """
extern volatile int count;
extern __thread int used, zero;
extern __thread int missing_tls;
extern int missing(void);
int dead(void) { return missing() + missing_tls; }
int main(void) { return used + count + zero++; }
"""
CPP = """
extern "C" __attribute__((noinline)) int live(int n) {
    try {
        if (n > 1) throw 42;
        return n;
    } catch (int value) { return value; }
}
"""
DEAD = """
extern "C" __attribute__((visibility("hidden"))) int gone(int n) {
    try {
        if (n) throw 3.14;
        return 1;
    } catch (double) { return 2; }
}
"""
ENTRY = 'extern "C" int live(int); int main(int argc, char **) { return live(argc); }'


def frames(path):
    image = path.read_bytes()
    off, size = sections(image)[".eh_frame_hdr"]
    count, = struct.unpack_from("<I", image, off+8)
    require(size == 12 + count * 8, (size, count))
    require(run("readelf", "-wf", path).count(" FDE cie=") == count, "stale FDEs")
    return count


def tls(path, reference):
    data = path.read_bytes()
    _, pos, size, mem, _ = tls_header(data, reference=reference)
    require((size, mem) == (8, 12), (path, size, mem))
    require(sorted(struct.unpack_from("<ii", data, pos)) == [17, 37], "wrong TLS initializers")


def regular(ref, cc, drivers):
    for name, body in [("data.o", DATA), ("client.o", CALLER)]:
        run(cc, *FLAGS, "-fPIC", "-c", "-x", "c", "-", "-o", name, source=body)
    inputs = ["client.o", "data.o"]
    for flag in ["--no-gc-sections", "--export-dynamic"]:
        run(ref, "-o", "dead", *GC, flag, *ARGS, *inputs, failure="uncaught exception")
    for i, order in enumerate([inputs, inputs[::-1]]):
        app = Path(f"tls-{i}")
        args = [*GC, *ARGS, *order]
        link(ref, app, args)
        execute(app, [42])
        tls(app, True)
        require(frames(app) == 2, "expected main and constructor")
        symbols = run("readelf", "--dyn-syms", "-W", app)
        for name in ["missing", "spare", "dead", "__tls_get_addr"]:
            require(name not in symbols, (name, symbols))
        for name in [".tdata", ".init_array", ".eh_frame", ".eh_frame_hdr"]:
            damaged(ref, app, args, name, 0, "uncaught exception")
    for driver in drivers:
        run("gcc", driver, "-pie", "-Wl,--gc-sections", "-o", "native", *inputs)
        execute(Path("native"), [42])
        tls(Path("native"), False)
        run(ref, "--compare-unwind", "native", *GC, *ARGS, *inputs)


def library(cc, body):
    # Make two independent FDEs use different records in one table.
    flags = ["-fno-reorder-blocks-and-partition"] if cc == "gcc" else []
    asm = run(cc, *FLAGS, *flags, "-fcf-protection=none", "-fno-stack-protector", "-fPIC",
              "-S", "-x", "c++", "-", "-o", "-", source=body)
    asm = re.sub(r"\.gcc_except_table\.[\w.]+", ".gcc_except_table", asm)
    run(cc, "-x", "assembler", "-c", "-", "-o", "library.o", source=asm)
    image = sections(Path("library.o").read_bytes())
    require(".gcc_except_table" in image, image)


def exceptions(ref, cc, drivers):
    run(cc, *FLAGS, "-fPIE", "-x", "c++", "-c", "-", "-o", "entry.o", source=ENTRY)
    observed = []
    for i, body in enumerate([CPP, DEAD + CPP, CPP + DEAD]):
        library(cc, body)
        args = [*GC, *ARGS, "entry.o", "library.o"]
        app = Path(f"cpp-{i}")
        link(ref, app, args)
        execute(app, [1, 42])
        image = sections(app.read_bytes())
        observed.append((frames(app), image[".gcc_except_table"][1]))
        symbols = run("readelf", "--dyn-syms", "-W", app)
        require("_ZTIi" in symbols and "_ZTId" not in symbols, symbols)
        for name in [".gcc_except_table", ".eh_frame_hdr", ".eh_frame", ".rela.dyn"]:
            damaged(ref, app, args, name, 0, "uncaught exception")
    require(len(set(observed)) == 1 and observed[0][0] == 2, observed)
    lib = Path("catch.so")
    args = [*GC, "-shared", "-soname", lib, "library.o"]
    link(ref, lib, args)
    require(frames(lib) == 1 and "_ZTId" not in run("readelf", "-Ws", lib), "dead catch")
    link(ref, "app", [*GC, "-rpath", "$ORIGIN", *ARGS, "entry.o", lib])
    execute(Path("app"), [1, 42])
    run(cc, *FLAGS, "-fPIE", "-x", "c", "-c", "-", "-o", "plain.o",
        source="int main(void) { return 42; }")
    plain = Path("plain")
    link(ref, plain, [*GC, *ARGS, "plain.o", "library.o"])
    execute(plain, [42])
    require(".gcc_except_table" not in sections(plain.read_bytes()) and frames(plain) == 1 and
            "libstdc++.so.6" not in needed(plain), "dead language dependency")
    link(ref, "exported", [*GC, "--export-dynamic", *ARGS, "plain.o", "library.o"])
    require(frames(Path("exported")) == 2, "missing exported frame")
    for driver in drivers:
        run("g++", driver, "-Wl,--gc-sections", "-o", "control", "entry.o", "library.o")
        execute(Path("control"), [1, 42])
        run(ref, "--compare-unwind", "control", *GC, *ARGS, "entry.o", "library.o")
        run("g++", driver, "-Wl,-rpath,$ORIGIN", "-o", "external", "entry.o", lib)
        execute(Path("external"), [1, 42])
        run(ref, "--compare-unwind", "external", *GC, *ARGS, "entry.o", lib)


def callbacks(ref, cc):
    run(cc, *FLAGS, "-fPIC", "-x", "c", "-c", "-", "-o", "need.o",
        source="extern int hook(void); int ask(void) { return hook(); }")
    link(ref, "need.so", ["-shared", "-soname", "need.so", "need.o"])
    run(cc, *FLAGS, "-fPIC", "-x", "c", "-c", "-", "-o", "relay.o",
        source="extern int ask(void); int relay(void) { return ask(); }")
    run("ld.bfd", "-rpath", "$ORIGIN", "-shared", "-soname", "relay.so", "-o",
        "relay.so", "relay.o", "need.so")
    for fn in ["ask", "relay"]:
        run(cc, *FLAGS, "-fPIE", "-x", "c", "-c", "-", "-o", "reply.o", source=f"""
            extern int {fn}(void);
            int hook(void) {{ return 42; }}
            int main(void) {{ return {fn}(); }}
        """)
        providers = ["need.so"] if fn == "ask" else ["relay.so", "--runtime", "need.so"]
        app = Path(fn)
        link(ref, app, [*GC, "-rpath", "$ORIGIN", *ARGS, "reply.o", "--as-needed", *providers])
        execute(app, [42])
        require(frames(app) == 2, "library callback discarded")


def as_needed(ref, cc):
    run(cc, *FLAGS, "-fPIC", "-x", "c", "-c", "-", "-o", "state.o",
        source="__thread int value = 42;")
    link(ref, "state.so", ["-shared", "-soname", "state.so", "state.o"])
    run(cc, *FLAGS, "-fPIC", "-x", "c", "-c", "-", "-o", "uses.o", source="""
        extern __thread int value;
        int unused(void) { return value; }
        int main(void) { return 42; }
    """)
    for flavor in ["ld.bfd", "ld.lld"]:
        app = Path(flavor)
        options = ["--flavor", flavor]
        args = [*GC, "-rpath", "$ORIGIN", *ARGS, "uses.o", "--as-needed", "state.so"]
        for mode in ["-o", "--check"]:
            run(ref, *options, mode, app, *args)
        execute(app, [42])
        require(("state.so" in needed(app)) == (flavor == "ld.bfd"), needed(app))
        require("value" not in run("readelf", "--dyn-syms", "-W", app), "dead TLS import")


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
            drivers = ["-fuse-ld=bfd"]
            if bald:
                Path("bin").mkdir()
                Path("bin/ld").symlink_to(bald)
                drivers.append("-B./bin/")
            regular(ref, cc, drivers)
            exceptions(ref, cc, drivers)
            callbacks(ref, cc)
            as_needed(ref, cc)
    print("Collected TLS, callbacks, live FDEs, shared LSDAs, exports and as-needed passed")


if __name__ == "__main__":
    main()
