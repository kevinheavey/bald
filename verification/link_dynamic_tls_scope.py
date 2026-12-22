"""Check independent mixed providers, competing symbols, GOT and COPY data."""

import argparse
from contextlib import chdir
from pathlib import Path
import shutil
import struct
import sys
import tempfile

from link_dynamic import sections
from link_dynamic_tls_indirect import build
from link_dynamic_tls_mixed import library, reference
from link_libc import ARGS
from link_reference_tools import at, execute, rela_entries, require, run, symbol_name


DATA = """
__attribute__((aligned(16))) int values[] = {1,2,3,4,5};
__attribute__((aligned(64))) int zero[2048];
int add(int n) { return n+5; }
"""
APP = """
extern __thread int state;
extern int add(int n), values[], zero[];
int main(void) { return add(++state) + values[4] + ++zero[2047]; }
"""
MISMATCH = "different application binding"


def provider(tool, obj, version="MATH_1"):
    Path("map").write_text(version+" { global: values; zero; add; local: *; };\n")
    run(tool, "-shared", "-soname", "math.so", "--version-script=map", obj, "-o", "peer/math.so")


def link(driver, obj, peers):
    run("gcc", driver, "-pie", "-Wl,-rpath,$ORIGIN", "-o", "peer/app", obj, *peers)
    execute(Path("peer/app"), 42)


def redirect(ref, opts, peers, image, rows, direct):
    # Keep every dynamic symbol and relocation intact. Redirect just
    # the values[4] instruction to the other array or its GOT entry.
    entries = run("nm", "-S", "peer/app").splitlines()
    [main] = [line.split() for line in entries if line.endswith(" T main")]
    addr, size = [int(n, 16) for n in main[:2]]
    start = at(image, addr)
    shift = 16 if direct else 0
    [i] = [i for i in range(size-3)
           if addr+i+4+struct.unpack_from("<i", image, start+i)[0] == rows[b"values"][1]+shift]
    bad = bytearray(image)
    struct.pack_into("<i", bad, start+i, rows[b"zero"][1]+shift-(addr+i+4))
    path = Path("peer/redirect")
    path.write_bytes(bad)
    path.chmod(0o755)
    execute(path, 37)
    for mode in ["--compare-tls", "--compare-unwind"]:
        run(ref, mode, path, *opts, "--against", *peers, failure="uncaught exception")


def application(ref, cc, tool, driver):
    peers = ["peer/state.so", "peer/math.so"]
    run(tool, "-shared", "-soname", "state.so", "state.o", "-o", peers[0])
    for direct in [False, True]:
        flags = ["-fPIE"] if direct else ["-fPIC", "-fno-plt"]
        if direct and cc != "gcc":
            flags.append("-fdirect-access-external-data")
        build(cc, "app.o", flags, APP)
        out, opts = reference(ref, f"original-{Path(tool).name}-{direct}", *ARGS, "app.o", "state.so", "math.so")
        execute(out, 42)
        provider(tool, "math.o")
        link(driver, "app.o", peers)
        for mode in ["--compare-tls", "--compare-unwind"]:
            run(ref, mode, "peer/app", *opts, "--against", *peers)
        run(ref, "--compare-unwind", "peer/app", *opts, "--against", *peers[::-1],
            failure="different runtime dependency order")
        image = Path("peer/app").read_bytes()
        sec = sections(image)
        rows = {symbol_name(image, sec, i, True): (p, site, k, i)
                for p, site, k, i, _ in rela_entries(image, sec, ".rela.dyn")}
        require(all(rows[n][2] == (5 if direct else 6) for n in [b"values", b"zero"]), rows)
        redirect(ref, opts, peers, image, rows, direct)
        if direct:
            # Move the entire object beyond the original BSS, keeping
            # the CRT completion flag clear even if it immediately
            # follows the last COPY. Misalign the new address by 8.
            p, site, _, i = max((rows[n] for n in [b"values", b"zero"]), key=lambda r: r[1])
            bad = bytearray(image)
            sym = sec[".dynsym"][0]+24*i
            extent, = struct.unpack_from("<Q", bad, sym+16)
            first, = struct.unpack_from("<Q", bad, 32)
            shifted = None
            for j in range(struct.unpack_from("<H", bad, 56)[0]):
                hdr = first+56*j
                kind, _, _, base, _, _, size = struct.unpack_from("<II5Q", bad, hdr)
                if kind == 1 and base <= site < base+size:
                    shifted = ((base+size+63) & ~63)+8
                    struct.pack_into("<Q", bad, hdr+40, shifted+extent-base)
            require(shifted is not None, "COPY outside PT_LOAD")
            for off in [p, sym+8]:
                struct.pack_into("<Q", bad, off, shifted)
            Path("bad").write_bytes(bad)
            run(ref, "--compare-unwind", "bad", *opts, "--against", *peers, failure=MISMATCH)
        if cc == "gcc":
            # Compare a file-backed zero array to the same BSS value.
            provider(tool, "filled.o")
            run(ref, "--compare-unwind", "peer/app", *opts, "--against", *peers)
            execute(Path("peer/app"), 42)
            provider(tool, "last.o")
            run(ref, "--compare-unwind", "peer/app", *opts, "--against", *peers, failure=MISMATCH)
            execute(Path("peer/app"), 43)
        for name in ["changed", "short", "type"]:
            provider(tool, name+".o")
            run(ref, "--compare-unwind", "peer/app", *opts, "--against", *peers, failure=MISMATCH)
            if name == "changed":
                execute(Path("peer/app"), 43)
        provider(tool, "math.o", "MATH_2")
        run(ref, "--compare-tls", "peer/app", *opts, "--against", *peers, failure=MISMATCH)


def competition(ref, tool, driver):
    # Both functions return the same value. Taking one definition away
    # leaves the correct status but changes which DSO wins the lookup.
    peers = ["peer/first.so", "peer/second.so"]
    for name in ["first", "second"]:
        run(tool, "-shared", "-soname", name+".so", name+".o", "-o", "peer/"+name+".so")
    _, opts = reference(ref, f"pick-{Path(tool).name}", *ARGS, "both.o", "first.so", "second.so")
    link(driver, "both.o", peers)
    run(ref, "--compare-unwind", "peer/app", *opts, "--against", *peers)
    run(tool, "-shared", "-soname", "first.so", "single.o", "-o", peers[0])
    execute(Path("peer/app"), 42)
    run(ref, "--compare-unwind", "peer/app", *opts, "--against", *peers, failure=MISMATCH)


def indirect_objects(ref, cc):
    library(ref, cc, "left", "int pick(void){return 5;} int left(void){return 0;}")
    library(ref, cc, "right", "int pick(void){return 5;} int right(void){return 0;}")
    build(cc, "nopick.o", [], "int left(void){return 0;}")
    source = """
        extern int pick(void), left(void), right(void);
        int add(void) { return pick()+left()+right(); }
    """
    library(ref, cc, "relay", source, "left.so", "right.so")
    build(cc, "indirect.o", ["-fno-plt"], source)
    build(cc, "relay-lib.o", ["-ftls-model=initial-exec"], """
        extern __thread int state;
        extern int add(void);
        int answer(void) { return state + add() + 7; }
    """)
    build(cc, "relay-main.o", ["-fPIE"], """
        extern __thread int state;
        extern int add(void);
        int main(void) { return state + add() + 7; }
    """)


def indirect(ref, tool, driver):
    # The direct providers and the two second-level libraries are all
    # independently linked. Discover the latter through the relay.
    files = ["state.so", "relay.so", "--runtime", "left.so", "right.so"]
    out, opts = reference(ref, f"relay-{Path(tool).name}", *ARGS, "relay-main.o", *files)
    execute(out, 42)
    soname = f"consumer-{Path(tool).name}.so"
    _, shared = reference(ref, soname, "-shared", "-soname", soname, "-z", "now",
                          "relay-lib.o", *files)
    peers = ["peer/"+name+".so" for name in ["state", "relay", "left", "right"]]
    for name in ["state", "left", "right"]:
        run(tool, "-shared", "-soname", name+".so", name+".o", "-o", "peer/"+name+".so")
    for obj in ["relay.o", "indirect.o"]:
        run(tool, "-shared", "-soname", "relay.so", "-rpath", "$ORIGIN", obj,
            *peers[2:], "-o", peers[1])
        run("gcc", driver, "-pie", "-Wl,-rpath,$ORIGIN,-rpath-link,peer", "-o", "peer/app",
            "relay-main.o", *peers[:2])
        execute(Path("peer/app"), 42)
        run(tool, "--eh-frame-hdr", "-shared", "-soname", soname, "-z", "now", "-rpath",
            "$ORIGIN", "-o", "peer/consumer.so", "relay-lib.o", *peers[:2])
        run(sys.executable, "-c",
            "import ctypes; assert ctypes.CDLL('./peer/consumer.so').answer() == 42")
        for mode in ["--compare-tls", "--compare-unwind"]:
            run(ref, mode, "peer/consumer.so", *shared, "--against", *peers)
            for suffix in [[], peers[2:], peers[2:][::-1]]:
                run(ref, mode, "peer/app", *opts, "--against", *peers[:2], *suffix)
            for suffix in [peers[2:3], [peers[2]]*2, [peers[0], peers[3]]]:
                run(ref, mode, "peer/app", *opts, "--against", *peers[:2], *suffix,
                    failure="different runtime-only dependencies")
    # A redundant edge can keep the same breadth-first discovery order.
    run(tool, "-shared", "-soname", "right.so", "right.o", "--no-as-needed", peers[2],
        "-o", peers[3])
    execute(Path("peer/app"), 42)
    run(ref, "--compare-unwind", "peer/app", *opts, "--against", *peers,
        failure="different application dependency edges")
    run(tool, "-shared", "-soname", "right.so", "right.o", "-o", peers[3])
    # Remove the first definition. The next library returns the same
    # value and every dependency name and edge stays the same.
    run(tool, "-shared", "-soname", "left.so", "nopick.o", "-o", peers[2])
    execute(Path("peer/app"), 42)
    for mode in ["--compare-tls", "--compare-unwind"]:
        for app, options in [("peer/app", opts), ("peer/consumer.so", shared)]:
            run(ref, mode, app, *options, "--against", *peers,
                failure="different library import binding")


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
            Path("peer").mkdir()
            tools = [("ld.bfd", "-fuse-ld=bfd")]
            if bald:
                Path("bin").mkdir()
                Path("bin/ld").symlink_to(bald)
                tools.append((bald, "-B./bin/"))
            library(ref, cc, "state", "__thread int state=30;")
            library(ref, cc, "math", DATA, version="MATH_1")
            build(cc, "changed.o", [], DATA.replace(",5};", ",6};"))
            build(cc, "short.o", [], DATA.replace(",5};", "};"))
            build(cc, "type.o", [], DATA.split("int add")[0]+"int add;")
            if cc == "gcc":
                build(cc, "filled.o", ["-fno-zero-initialized-in-bss"],
                      DATA.replace("zero[2048];", "zero[2048] = {0};"))
                build(cc, "last.o", [], DATA.replace("zero[2048];", "zero[2048] = {[2047] = 1};"))
            library(ref, cc, "first", "__thread int token=37; int value(void){return 5;}")
            library(ref, cc, "second", "int value(void){return 5;} int tag(void){return 0;}")
            build(cc, "single.o", [], "__thread int token=37;")
            build(cc, "both.o", [], """
                extern __thread int token;
                extern int value(void), tag(void);
                int main(void) {return token + value() + tag();}
                """)
            indirect_objects(ref, cc)
            for tool, driver in tools:
                indirect(ref, tool, driver)
                application(ref, cc, tool, driver)
                competition(ref, tool, driver)
    print("Mixed scopes passed independent relay bindings, versioned COPY, GOT and competing providers")


if __name__ == "__main__":
    main()
