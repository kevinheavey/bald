"""Bind GD, LD and descriptors to a regular definition and preserve imported lookups."""

import argparse
from contextlib import chdir
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

from link_dynamic import damaged, sections
from link_dynamic_objects import link
from link_libc import ARGS, exercise
from link_reference_tools import at, rela_entries, require, run, symbol_name


STATE = """
__thread long v[2] = {33, 3};
__thread long tail __attribute__((aligned(64)));
"""
USES = """
extern __thread long v[2], tail;
long *get(void) { return &v[1]; }
long *last(void) { return &tail; }
long step(long n) { tail++; return (v[0] += n) + tail + v[1]; }
"""
DRIVER = """
#include <pthread.h>
extern __thread long v[2], tail;
extern long *get(void), *last(void), step(long);
static long *parent;
static void *worker(void *arg) {
    if (last() == parent || get() != v+1 || last() != &tail) return 0;
    if (v[0] != 33 || tail || step(1) != 38 || tail != 1) return 0;
    *get() = 100;
    return arg;
}
int main(void) {
    pthread_t thread;
    void *reply;
    parent = last();
    if (parent != &tail || get() != v+1 || step(5) != 42) return 1;
    if (pthread_create(&thread, 0, worker, &thread) ||
        pthread_join(thread, &reply) || reply != &thread) return 2;
    return v[0] + *get() + *parent;
}
"""


def build(cc, stem, body, *flags):
    run(cc, "-O2", "-fPIC", *flags, "-x", "c", "-c", "-o", stem+".o", "-", source=body)


def run_all(ref, bald, files, *opts):
    out = Path("client")
    out.unlink(missing_ok=True)
    args = [*ARGS, "-rpath", "$ORIGIN", *opts, *files]
    link(ref, out, args)
    exercise(out, b"")
    for flag in ["-fuse-ld=bfd"] + (["-B./bin/"] if bald else []):
        run("gcc", flag, "-pie", "-Wl,-rpath,$ORIGIN", "-o", "other", *opts, *files, "-pthread")
        exercise(Path("other"), b"")
        run(ref, "--compare-tls", "other", *args)
        run(ref, "--compare-unwind", "other", *args)
    return out, args


def inspect(ref, out, args, model):
    data = out.read_bytes()
    sec = sections(data)
    require("__tls_get_addr" not in run("readelf", "-Ws", out), "unnecessary resolver")
    require(".eh_frame_hdr" in sec and "DTP" not in run("readelf", "-Wr", out), sec)
    table, size = sec[".dynsym"]
    [base] = [at(data, struct.unpack_from("<Q", data, table+24*i+8)[0]) for i in range(size//24)
              if symbol_name(data, sec, i, True) == b"get"]
    src = Path("uses.o").read_bytes()
    obj = sections(src)
    rows = list(rela_entries(src, obj, ".rela.text"))
    seen = set()
    tp = bytes.fromhex("64488b042500000000")
    for i, (p, off, kind, idx, addend) in enumerate(rows):
        if kind not in (19, 20, 21, 34):
            continue
        target = symbol_name(src, obj, idx, False)
        value = {b"v": -128, b"tail": -64}[target]
        if kind == 21:
            start, expected = off, struct.pack("<i", value+addend)
        else:
            call, second, k, _, _ = rows[i+1]
            word = struct.pack("<i", value)
            if kind == 19:
                start, expected = off-4, tp + bytes.fromhex("488d80") + word
            elif kind == 20:
                start, expected = off-3, b"\x66" * (3 if k == 4 else 4) + tp
            else:
                start, expected = off-3, bytes.fromhex("48c7c0") + word + b"\x66\x90"
        site = base+start
        require(data[site:site+len(expected)] == expected, (site, kind, expected))
        if kind in seen:
            continue
        seen.add(kind)
        for delta in [0, len(expected)-1]:
            damaged(ref, out, args, ".text", site+delta-sec[".text"][0], "uncaught exception")
        points = [obj[".text"][0]+start, obj[".text"][0]+off, p+12]
        if kind != 21:
            points.extend([p+16, call, call+12, call+16, obj[".text"][0]+second-1])
        else:
            points.append(p+20)
        for pos in set(points):
            broken = bytearray(src)
            broken[pos] ^= 1
            Path("bad.o").write_bytes(broken)
            run(ref, "-o", "bad", *["bad.o" if f == "uses.o" else f for f in args],
                failure="uncaught exception")
    require(seen == model, seen)


def module_base(ref, bald, cc):
    # Older Clang still supplies a caller for GCC's GNU2 object.
    probe = subprocess.run([cc, "-mtls-dialect=gnu2", "-x", "c", "-c", "-o", "/dev/null", "-"],
                           input=b"", capture_output=True)
    generator = "gcc" if probe.returncode != 0 else cc
    build(generator, "module", """
static __thread volatile int local = 17;
__thread volatile int exported = 11;
__attribute__((visibility("hidden"))) __thread volatile int hidden = 3;
static __thread int zero __attribute__((aligned(64)));
int *pointer(void) { return &zero; }
int value(void) { return local + hidden + exported; }
""", "-mtls-dialect=gnu2", "-ffunction-sections", "-fdata-sections")
    build(cc, "reader", """
#include <pthread.h>
int value(void);
int *pointer(void);
static int *owner;
static void *check(void *arg) {
    if (pointer() == owner || value() != 31 || *pointer()) return 0;
    *pointer() = 12;
    return arg;
}
int main(void) {
    pthread_t t;
    void *p;
    owner = pointer();
    if (*owner || value() != 31) return 1;
    *owner = 11;
    if (pthread_create(&t, 0, check, &t) || pthread_join(t, &p) || p != &t) return 2;
    return value() + *owner;
}
""", "-fPIE")
    src = Path("module.o").read_bytes()
    sec = sections(src)
    rows = list(rela_entries(src, sec, ".rela.text.value"))
    [(a, field, _, idx, _)] = [r for r in rows if r[2] == 34 and
                                symbol_name(src, sec, r[3], False) == b"_TLS_MODULE_BASE_"]
    [marker] = [r[0] for r in rows if r[2] == 35 and r[3] == idx]
    dtp = [r[1] for r in rows if r[2] == 21]
    require(len(dtp) == 2, rows)
    objects = ["reader.o", "module.o"]
    args = ["--gc-sections", *ARGS, *objects]
    for i, flag in enumerate([None, "-fuse-ld=bfd"] + (["-B./bin/"] if bald else [])):
        out = Path(f"module-{i}")
        if flag:
            run("gcc", flag, "-pie", "-Wl,--gc-sections", "-o", out, *objects, "-pthread")
        else:
            link(ref, out, args)
            require("_TLS_MODULE_BASE_" not in run("readelf", "-Ws", out), "exported the module marker")
        exercise(out, b"")
        for mode in ["--compare-tls", "--compare-unwind"]:
            run(ref, mode, out, *args)
        data = out.read_bytes()
        base = defined(data, b"value", not flag)
        for offset in [field-3, field, field+4, *dtp]:
            bad = bytearray(data)
            bad[at(data, base+offset)] ^= 1
            Path("wrong-base").write_bytes(bad)
            run(ref, "--compare-tls", "wrong-base", *args, failure="uncaught exception")
    for pos in [sec[".symtab"][0]+24*idx+4, sec[".text.value"][0]+field-1,
                a+16, marker, marker+12, marker+16]:
        bad = bytearray(src)
        bad[pos] ^= 1
        Path("broken.o").write_bytes(bad)
        run(ref, "-o", "bad", *args[:-1], "broken.o", failure="uncaught exception")
        require(not Path("bad").exists(), "published a malformed module descriptor")


def defined(data, name, dynamic):
    sec = sections(data)
    table, size = sec[".dynsym" if dynamic else ".symtab"]
    [address] = [struct.unpack_from("<Q", data, table+24*i+8)[0] for i in range(size//24)
                 if symbol_name(data, sec, i, dynamic) == name]
    return address


def programs(ref, bald, cc):
    build(cc, "state", STATE, "-fPIE", "-fdata-sections")
    build(cc, "driver", DRIVER, "-fPIE", "-ffunction-sections")
    models = [({19}, []), ({20, 21}, ["-ftls-model=local-dynamic"])]
    if cc == "gcc":
        models.append(({34}, ["-mtls-dialect=gnu2"]))
    for model, flags in models:
        for indirect in [[], ["-fno-plt"], ["-fno-plt", "-Wa,-mrelax-relocations=no"]]:
            if indirect and 34 in model:
                continue
            build(cc, "uses", USES, *flags, *indirect)
            files = ["driver.o", "uses.o", "state.o"]
            out, args = run_all(ref, bald, files if indirect else files[::-1],
                                "-z", "now" if indirect else "lazy")
            inspect(ref, out, args, model)
    build(cc, "only", "static __thread volatile long a = 41; int main(void) {return ++a;}")
    run_all(ref, bald, ["only.o"])


def mixed(ref, bald, cc):
    build(cc, "provider", "__thread long y = 4;")
    link(ref, "remote.so", ["-shared", "-soname", "remote.so", "provider.o"])
    for flags in [[], ["-fno-plt"], ["-mtls-dialect=gnu2"]] if cc == "gcc" else [[], ["-fno-plt"]]:
        build(cc, "both", """
            extern __thread long v[2], y;
            int main(void) { return v[0] + v[1] + ++y + 1; }
            """, *flags)
        out, _ = run_all(ref, bald, ["both.o", "state.o", "remote.so"])
        image = out.read_bytes()
        sec = sections(image)
        rows = [(symbol_name(image, sec, i, True), k) for _, _, k, i, _ in
                rela_entries(image, sec, ".rela.dyn") if k in (16, 17, 18, 36)]
        desc = "-mtls-dialect=gnu2" in flags
        require(rows == ([(b"y", 36)] if desc else [(b"y", 16), (b"y", 17)]), rows)
        require(("__tls_get_addr" in run("readelf", "-Ws", out)) != desc, flags)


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
            if bald:
                Path("bin").mkdir()
                Path("bin/ld").symlink_to(bald)
            module_base(ref, bald, cc)
            programs(ref, bald, cc)
            mixed(ref, bald, cc)
    print("Lean executable GD, LD and descriptor relaxation passed pthread and mixed import checks")


if __name__ == "__main__":
    main()
