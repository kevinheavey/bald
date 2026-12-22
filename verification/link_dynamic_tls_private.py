"""Mix local-dynamic, GD, IE and TLSDESC across PIC files and replay glibc's TLS words."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import chdir
import ctypes as ct
import os
from pathlib import Path
import struct
import sys
import tempfile
from threading import Barrier

from link_dynamic import sections
from link_dynamic_objects import link
from link_dynamic_tls_indirect import build, HELPER
from link_reference import named_sections
from link_reference_tls import tls_header
from link_libc import INTERP
from link_reference_tools import rela_entries, require, run, symbol_name


DATA = """
__attribute__((visibility("hidden"))) __thread long s5_local = 17;
__attribute__((visibility("hidden"),aligned(64))) __thread long s5_zero;
volatile long s5_bias;
static void __attribute__((constructor)) init(void) { s5_bias = 23; }
long adjust(long n) { return n + s5_bias - 23; }
long *private_zero(void) { return &s5_zero; }
void *s5_tp(void) { return __builtin_thread_pointer(); }
"""
USE = """
extern __attribute__((visibility("hidden"))) __thread long s5_local, s5_zero;
extern __thread long s5_x, s5_y;
static __thread long s5_calls;
extern long adjust(long);
long *private_init(void) { return &s5_local; }
long *private_calls(void) { return &s5_calls; }
long *gd_x(void) { return &s5_x; }
long *gd_y(void) { return &s5_y; }
long read_tls(void) { return adjust(s5_x + s5_y + s5_local + s5_zero + s5_calls); }
void update(long n) { s5_zero += n; ++s5_calls; s5_local += n; s5_y += n; }
"""
SLOTS = """
extern __thread long s5_x, s5_y;
long *MODEL_x(void) { return &s5_x; }
long *MODEL_y(void) { return &s5_y; }
"""
OPTIONS = ["-shared", "-soname", "mixed.so", "-z", "now", "-z", "relro", "-z", "pack-relative-relocs"]
THREADS = 4


def observe(path, public=None, preload=False, private=False):
    data = path.read_bytes()
    sec = sections(data)
    lib = ct.CDLL(str(path), mode=os.RTLD_NOW | os.RTLD_NOLOAD)
    dep = ct.CDLL("tls.so", mode=os.RTLD_NOW | os.RTLD_NOLOAD)
    front = ct.CDLL("override.so", mode=os.RTLD_NOW | os.RTLD_NOLOAD) if preload else None
    initial = [91 if preload and public == "s5_x" else 42, 91 if preload and public == "s5_y" else 0]
    info = ct.CDLL(None).dlinfo
    info.argtypes = [ct.c_void_p, ct.c_int, ct.POINTER(ct.c_size_t)]

    def query(handle, kind):
        value = ct.c_size_t()
        require(not info(handle._handle, kind, ct.byref(value)) and value.value, ("dlinfo", kind))
        return value.value

    def word(p):
        return ct.c_uint64.from_address(p).value

    bias = word(query(lib, 2))
    helper = ct.cast(ct.CDLL(None).__tls_get_addr, ct.c_void_p).value
    cells = []
    resolver = 0
    for name in [".rela.dyn", ".rela.plt"]:
        if name not in sec:
            continue
        for _, site, k, i, _ in rela_entries(data, sec, name):
            if k in (6, 7) and symbol_name(data, sec, i, True) == HELPER:
                require(word(bias+site) == helper, "wrong TLS resolver")
            elif k not in (16, 17, 18, 36):
                continue
            cells.extend([site, word(bias+site)])
            if k == 36 or (k == 16 and not i):
                cells.append(word(bias+site+8))
            if k == 36:
                resolver = word(bias+site)
    print(bias, query(lib, 9), query(dep, 9), resolver, helper, *([query(front, 9)] if front else []))
    print(*cells)
    names = ["s5_tp", "private_init", "private_zero", "private_calls",
             "gd_x", "gd_y", "ie_x", "ie_y", "desc_x", "desc_y"]
    calls = [getattr(lib, name) for name in names]
    for call in calls:
        call.restype = ct.c_void_p
        call.argtypes = []
    private_calls = []
    if private:
        for model in ["ie", "desc"]:
            for name in ["local", "zero", "both"]:
                call = getattr(lib, model+"_"+name)
                call.restype = ct.c_long if name == "both" else ct.c_void_p
                call.argtypes = []
                private_calls.append(call)
    lib.read_tls.restype = ct.c_long
    lib.update.argtypes = [ct.c_long]
    lib.update.restype = None
    barrier = Barrier(THREADS, timeout=10)

    def worker(seed):
        tp, *addrs = [call() for call in calls]
        base, ext = query(lib, 10), query(dep, 10)
        require(addrs[3:] == addrs[3:5]*3 and addrs[1] % 64 == 0 and
                [word(p) for p in addrs[:5]] == [17, 0, 0, *initial] and lib.read_tls() == 17+sum(initial),
                ("wrong TLS initialization", addrs))
        for i, name in enumerate(["s5_x", "s5_y"]):
            target = (front or lib) if name == public else dep
            require(ct.addressof(ct.c_long.in_dll(target, name)) == addrs[3+i], ("wrong provider", name))
        if private:
            require([f() for f in private_calls] == [*addrs[:2], 17]*2, "interposed private TLS")
            require([ct.c_long.in_dll(front, name).value for name in ["s5_local", "s5_zero"]] ==
                    [91, 92], "preloaded TLS definitions")
        if public:
            require(lib.agrees() == 1, "provider and consumer disagree on the winning TLS addresses")
            own = ct.c_long.in_dll(lib, public)
            external = ct.c_long.in_dll(dep, public)
            require(ct.addressof(own) != ct.addressof(external), "coalesced TLS across modules")
        barrier.wait()
        lib.update(seed)
        barrier.wait()
        require([word(p) for p in addrs[:5]] == [17+seed, seed, 1, initial[0], initial[1]+seed] and
                lib.read_tls() == 18+sum(initial)+3*seed and [call() for call in calls[1:]] == addrs,
                "wrong or shared TLS update")
        if private:
            require([f() for f in private_calls] == [*addrs[:2], 17+2*seed]*2,
                    "private updates use the wrong block")
        if public:
            # Write through the selected TLS address. Losing definitions
            # in the same process must retain their own initial values.
            ct.c_long.from_address(addrs[3 if public == "s5_x" else 4]).value = 100+seed
            start = 42 if public == "s5_x" else 0
            require(own.value == (start if front else 100+seed) and external.value == start,
                    ("changed losing TLS definition", public))
        return [tp, base, ext, *addrs, *([query(front, 10)] if front else [])]

    with ThreadPoolExecutor(max_workers=THREADS) as pool:
        rows = list(pool.map(worker, range(1, THREADS+1)))
    require(len({r[0] for r in rows}) == THREADS and
            len({p for r in rows for p in r[3:8]}) == 5*THREADS, "overlapping addresses")
    for row in rows:
        print(*row)


def malformed(ref, args, expected):
    data = Path("use.o").read_bytes()
    sec = sections(data)
    text = sec[".text.private_init"][0]
    lead, call, off = rela_entries(data, sec, ".rela.text.private_init")
    require((lead[2], call[2], off[2]) == (20, expected, 21) and
            symbol_name(data, sec, call[3], False) == HELPER, "expected indirect TLSLD")
    [stack] = named_sections(data, ".note.GNU-stack")
    for pos, fmt, value, reason in [
            (text+call[1]-1, "B", 0x25, "invalid local-dynamic instruction"),
            (call[0]+8, "I", 4, "unpaired TLSLD"),
            (call[0]+12, "I", lead[3], "unpaired TLSLD"),
            (off[0]+16, "q", 8, "local TLS addend outside contribution"),
            (stack+8, "Q", 4, "unsupported stack request")]:
        buf = bytearray(data)
        struct.pack_into("<"+fmt, buf, pos, value)
        Path("bad.o").write_bytes(buf)
        run(ref, "-o", "invalid", *["bad.o" if a == "use.o" else a for a in args], failure=reason)
        require(not Path("invalid").exists(), "published invalid TLSLD input")


    # Keep the LD code but remove hidden visibility from both the
    # declaration and the definition. A public definition can interpose.
    for name in ["use.o", "data.o"]:
        buf = bytearray(Path(name).read_bytes())
        sec = sections(buf)
        sym, size = sec[".symtab"]
        [target] = [i for i in range(1, size//24) if symbol_name(buf, sec, i, False) == b"s5_local"]
        buf[sym+24*target+5] = 0
        Path("public-"+name).write_bytes(buf)
    bad = ["public-"+a if a in ("data.o", "use.o") else a for a in args]
    run(ref, "-o", "invalid", *bad, failure="preemptible local-dynamic target")
    require(not Path("invalid").exists(), "bound interposable TLS locally")


def bad_gd(ref, args):
    data = Path("use.o").read_bytes()
    sec = sections(data)
    text = sec[".text.private_init"][0]
    lead, call = rela_entries(data, sec, ".rela.text.private_init")
    require((lead[2], call[2]) == (19, 41), "expected private GD with GOT call")
    for pos, reason in [(text+lead[1]-4, "invalid private global-dynamic"),
                        (text+call[1]-2, "invalid private global-dynamic"),
                        (lead[0]+16, "wrong addend"), (call[0]+16, "wrong addend")]:
        buf = bytearray(data)
        buf[pos] ^= 1
        Path("bad.o").write_bytes(buf)
        run(ref, "-o", "invalid", *["bad.o" if a == "use.o" else a for a in args], failure=reason)
        require(not Path("invalid").exists(), "published invalid private TLSGD input")


def inspect(ref, path, args, count=1):
    image = path.read_bytes()
    sec = sections(image)
    hdr, start, _, _, align = tls_header(image)
    require(align == 64 and ".relr.dyn" in sec and ".eh_frame_hdr" in sec, (align, sec, "missing TLS, RELR or frames"))
    names = {symbol_name(image, sec, i, True) for i in range(1, sec[".dynsym"][1]//24)}
    require(not names.intersection({b"s5_calls", b"s5_local", b"s5_zero"}), "escaped private symbol")
    tuples = [r for r in rela_entries(image, sec, ".rela.dyn") if r[2:4] == (16, 0)]
    require(len(tuples) == count, ("private tuples", tuples, count))
    end = sum(sec[".got"])
    require([r[1] for r in tuples] == list(range(end-16*count, end, 16)), "misplaced tuples")
    offsets = [struct.unpack_from("<Q", image, r[1]+8)[0] for r in tuples]
    require(all(r[4] == 0 and image[r[1]:r[1]+8] == bytes(8) for r in tuples) and
            (offsets == [0] if count == 1 else len(set(offsets)) == 3), ("private offsets", offsets))
    pos, site, *_ = tuples[0]
    require(run("readelf", "-Wr", path).count("__tls_get_addr@GLIBC_2.3 ") == 2, "resolver version")
    for at in [hdr+32, hdr+40, start, site, pos, pos+12, pos+16, *(r[1]+8 for r in tuples)]:
        buf = bytearray(image)
        buf[at] ^= 1
        Path("damaged").write_bytes(buf)
        run(ref, "--check", "damaged", *args, failure="uncaught exception")


def rewritten(ref, out, args):
    # With an IE slot already present, GNU can rewrite GD to a TP
    # load and an add from that slot, even inside this shared object.
    data = out.read_bytes()
    start, size = sections(data)[".text"]
    op = bytes.fromhex("64 48 8b 04 25 00 00 00 00 48 03 05")
    p = data.find(op, start, start+size)
    if p >= 0:
        for pos in [p+1, p+10, p+12]:
            bad = bytearray(data)
            bad[pos] ^= 1
            Path("damaged").write_bytes(bad)
            run(ref, "--compare-tls", "damaged", *args, failure="different named TLS access")


def replay(ref, out, objects, trace):
    exe = ref.with_name("DynTlsLocalReplay")
    args = [exe, out, "trace", *objects]
    Path("trace").write_text(trace)
    run(*args)
    rows = [line.split() for line in trace.splitlines()]
    permuted = rows[2].copy()
    permuted[3], permuted[5] = permuted[5], permuted[3]
    Path("trace").write_text("\n".join(" ".join(row) for row in [*rows[:2], permuted, *rows[3:]])+"\n")
    run(*args, failure="private TLS address")
    for i, j, n, reason in [(0, 1, 0, "private TLS module number"),
                             (0, 1, rows[0][2], "private TLS module number"),
                             (1, 1, 0, "loaded TLS cells"),
                             (2, 3, 0, "private TLS address"),
                             (3, 10, 0, "imported TLS address")]:
        orig = rows[i][j]
        rows[i][j] = str(n)
        Path("trace").write_text("\n".join(" ".join(row) for row in rows)+"\n")
        run(*args, failure=reason)
        rows[i][j] = orig


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--clang", default="clang")
    args = parser.parse_args()
    ref = args.ref.resolve()
    tools = [ref, "ld.bfd"] + ([args.bald.resolve()] if args.bald else [])
    flags = ["-ffunction-sections", "-fdata-sections"]
    with tempfile.TemporaryDirectory() as root, chdir(root):
        build("gcc", "vars.o", [], "__thread long s5_x = 42; __thread long s5_y;")
        link(ref, "tls.so", ["-shared", "-soname", "tls.so", "vars.o"])
        build("gcc", "changed.o", [], "__thread long s5_x = 41; __thread long s5_y;")
        for tool in tools[1:]:
            for stem in ["vars", "changed"]:
                run(tool, "-shared", "-soname", "tls.so", "-o", f"{stem}-{Path(tool).name}.so", stem+".o")
        build("gcc", "ie.o", [*flags, "-ftls-model=initial-exec"], SLOTS.replace("MODEL", "ie"))
        build("gcc", "desc.o", [*flags, "-mtls-dialect=gnu2"], SLOTS.replace("MODEL", "desc"))
        # GCC emits private TLSGD at -O0. Combine three distinct targets
        # with a shared LD tuple, then switch both files to GD.
        cases = [
            ("gcc", [], [], 1), (args.clang, [], [], 1),
            ("gcc", [], ["-Wa,-mrelax-relocations=no"], 1),
            ("gcc", [], ["-O0"], 4), ("gcc", ["-O0"], ["-O0"], 3),
        ]
        for i, (cc, data_flags, extra, count) in enumerate(cases):
            build(cc, "data.o", [*flags, "-fplt", *data_flags], DATA)
            build(cc, "use.o", [*flags, "-fno-plt", *extra], USE)
            objects = ["data.o", "use.o", "ie.o", "desc.o"]
            if i == 1:
                objects.reverse()
            options = [*OPTIONS, *objects, "tls.so"]
            if count == 1:
                malformed(ref, options, 9 if extra else 41)
            else:
                bad_gd(ref, options)
            for tool in tools:
                out = Path(f"mixed-{i}-{Path(tool).name}.so")
                runtime = [] if tool == ref else ["--eh-frame-hdr", INTERP]
                run(tool, "-o", out, *options, *runtime)
                run(ref, "--compare-tls", out, *options)
                run(ref, "--compare-unwind", out, *options)
                if tool != ref:
                    against = ["--against", f"vars-{Path(tool).name}.so"]
                    run(ref, "--compare-tls", out, *options, *against)
                    run(ref, "--compare-unwind", out, *options, *against)
                    if i == 0:
                        rewritten(ref, out, options)
                        run(ref, "--compare-tls", out, *options, "--against", f"changed-{Path(tool).name}.so",
                            failure="different shared TLS provider")
                if tool == ref:
                    run(ref, "--check", out, *options)
                    inspect(ref, out, options, count)
                trace = run("env", f"LD_LIBRARY_PATH={root}", f"LD_PRELOAD={out.resolve()}",
                            sys.executable, Path(__file__).resolve(), "--observe", out.resolve())
                if tool == ref:
                    replay(ref, out, objects, trace)
    print("Mixed TLSLD, GD, IE and TLSDESC with private storage and live glibc replay passed")


if __name__ == "__main__":
    if sys.argv[1:2] == ["--observe"]:
        observe(Path(sys.argv[2]))
    else:
        main()
