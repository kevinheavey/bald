"""Read private IE offsets and GNU2 descriptors in a TLS dependency."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from link_dynamic import sections
from link_dynamic_objects import link
from link_dynamic_tls_indirect import build
from link_dynamic_tls_private import DATA, OPTIONS, SLOTS, USE, observe
from link_libc import ARGS, INTERP, exercise
from link_reference_frame_audit import without_sections
from link_reference_tls import tls_header
from link_reference_tools import at, rela_entries, require, run, symbol_name


LIBRARY = """
static __thread volatile int local = 17;
__attribute__((visibility("hidden"))) __thread volatile int hidden = 3;
__thread volatile int visible = 11;
static __thread int zero __attribute__((aligned(64)));
int *where(void) { return &zero; }
int value(void) { return local + hidden + visible; }
"""
MAIN = """
#include <pthread.h>
extern __thread volatile int visible;
int *where(void);
int value(void);
static int *initial;
static void *worker(void *arg) {
    if (where() == initial || *where() || visible != 11 || value() != 31) return 0;
    visible = 0;
    *where() = 100;
    return value() == 20 ? arg : 0;
}
int main(void) {
    pthread_t t;
    void *p;
    initial = where();
    if (*initial || value() != 31) return 1;
    *initial = 6;
    visible = 16;
    if (pthread_create(&t, 0, worker, &t) || pthread_join(t, &p) || p != &t) return 2;
    return value() + *initial;
}
"""


def mutations(ref, data, args, kind):
    sec = sections(data)
    header, _, _, length, _ = tls_header(data)
    tls = struct.unpack_from("<Q", data, header+16)[0]
    rows = [r for table in [".rela.dyn", ".rela.plt"] if table in sec
            for r in rela_entries(data, sec, table) if r[2] == kind]
    private = [r for r in rows if not r[3]]
    require(private and any(r[3] for r in rows), rows)
    p = private[0][0]
    changes = [(p+16, length), (p+16, 2**64-1), (p, tls)]
    if kind == 18:
        start, size = sec[".dynamic"]
        [flags] = [i+8 for i in range(start, start+size, 16)
                   if struct.unpack_from("<Q", data, i)[0] == 30]
        changes.append((flags, struct.unpack_from("<Q", data, flags)[0] & ~16))
    else:
        # The second word of the descriptor belongs to the same request.
        other = next(r for r in rows if r[3])
        changes.append((other[0], private[0][1]+8))
    for pos, value in changes:
        bad = without_sections(data)
        struct.pack_into("<Q", bad, pos, value)
        Path("broken.so").write_bytes(bad)
        run(ref, "-o", "invalid", *args, "broken.so", failure="uncaught exception")
        require(not Path("invalid").exists(), ("bad private TLS library", pos, value))


def redirects(ref, data, kind, args, out):
    sec = sections(data)
    rows = [r for table in [".rela.dyn", ".rela.plt"] if table in sec
            for r in rela_entries(data, sec, table) if r[2] == kind and not r[3]]
    # Keep all offsets in bounds. Every change must still be rejected
    # when the executable and public symbol table stay byte-identical.
    a = rows[0]
    b = rows[-1]
    length = tls_header(data)[3]
    changes = [[(a[0]+16, (a[4]+4) % length)]]
    if a[4] != b[4]:
        changes.append([(a[0]+16, b[4]), (b[0]+16, a[4])])
    for edits in changes:
        bad = without_sections(data)
        for pos, value in edits:
            struct.pack_into("<Q", bad, pos, value)
        Path("broken.so").write_bytes(bad)
        for mode in ["--compare-tls", "--compare-unwind"]:
            run(ref, mode, out, *args, "private.so", "--against", "broken.so",
                failure="different private TLS dependency")


def damaged_objects(ref, opts, kind):
    src = Path("private.o").read_bytes()
    sec = sections(src)
    rels = list(rela_entries(src, sec, ".rela.text.where"))
    text = sec[".text.where"][0]
    expected = 22 if kind == 18 else 34
    [(r, off, _, _, _)] = [row for row in rels if row[2] == expected]
    points = [r+16, r+15, text+off-1, text+off]
    if kind == 36:
        [marker] = [row[0] for row in rels if row[2] == 35]
        points.extend([marker, marker+12, marker+16, text+off+4])
        d = list(rela_entries(src, sec, ".rela.text.value"))
        require(any(row[2] == 21 for row in d), d)
        points.extend(row[0]+20 for row in d if row[2] == 21)
    for pos in points:
        bad = bytearray(src)
        bad[pos] ^= 1
        Path("wrong.o").write_bytes(bad)
        run(ref, "-o", "invalid", *opts[:-1], "wrong.o", failure="uncaught exception")
        require(not Path("invalid").exists(), ("accepted malformed private TLS access", pos))


def damaged_output(ref, opts, data, kind, reference):
    sec = sections(data)
    symbols, length = sec[".dynsym"]

    def address(name):
        [value] = [struct.unpack_from("<Q", data, symbols+24*i+8)[0] for i in range(length//24)
                   if symbol_name(data, sec, i, True) == name]
        return value

    src = Path("private.o").read_bytes()
    obj = sections(src)
    [field] = [r[1] for r in rela_entries(src, obj, ".rela.text.where") if r[2] in (22, 34)]
    pc = at(data, address(b"where")+field)
    pos = next(r[0] for table in [".rela.dyn", ".rela.plt"] if table in sec
               for r in rela_entries(data, sec, table) if r[2] == kind and r[3] == 0)
    changes = [pc-1, pc, pos+12, pos+16]
    if kind == 36:
        changes.append(pc+4)
        changes.extend(at(data, address(b"value")+r[1])
                       for r in rela_entries(src, obj, ".rela.text.value") if r[2] == 21)
    for offset in changes:
        bad = bytearray(data)
        bad[offset] ^= 1
        if reference:
            Path("broken.so").write_bytes(bad)
            run(ref, "--check", "broken.so", *opts, failure="uncaught exception")
        Path("broken.so").write_bytes(without_sections(bad))
        run(ref, "--compare-tls", "broken.so", *opts, failure="uncaught exception")
        if offset == pos+16:
            run(ref, "--compare-unwind", "broken.so", *opts, failure="uncaught exception")


def private_only(ref, tools, cc, flag):
    # No dynamic STT_TLS or resolver can supply this module's base.
    build(cc, "only.o", [flag, "-ffunction-sections", "-fdata-sections"], """
static __thread volatile int zero __attribute__((aligned(64)));
static __thread int dead __attribute__((used)) = 99;
int set(void) { return zero += 21; }
""")
    opts = ["-shared", "-soname", "only.so", "--gc-sections", "-z", "now", "only.o"]
    for i, tool in enumerate([ref, *tools]):
        out = Path(f"private-{i}.so")
        out.unlink(missing_ok=True)
        if tool == ref:
            link(ref, out, opts)
        else:
            run(tool, "-o", out, "--eh-frame-hdr", *opts)
        require(" TLS " not in run("readelf", "--dyn-syms", "-W", out), "published private TLS")
        require(tls_header(out.read_bytes())[2:4] == (0, 4), "dead TLS survived collection")
        out.write_bytes(without_sections(out.read_bytes()))
        for mode in ["--compare-tls", "--compare-unwind"]:
            run(ref, mode, out, *opts)
        code = "import ctypes, sys; f=ctypes.CDLL(sys.argv[1]).set; print(f(), f())"
        require(run(sys.executable, "-c", code, out.resolve()).strip() == "21 42", out)


def providers(ref, tools, cc, flag, kind):
    private_only(ref, tools, cc, flag)
    build(cc, "private.o", [flag, "-ffunction-sections", "-fdata-sections"], LIBRARY)
    build(cc, "main.o", ["-fPIE"], MAIN)
    args = ["-rpath", "$ORIGIN", *ARGS, "main.o"]
    lib = Path("private.so")
    opts = ["-shared", "-soname", lib, "private.o"]
    out = Path("client")
    damaged_objects(ref, opts, kind)
    for i, tool in enumerate([ref, *tools]):
        if tool == ref:
            lib.unlink(missing_ok=True)
            link(ref, lib, opts)
        else:
            run(tool, "--eh-frame-hdr", "-o", lib, *opts)
        data = lib.read_bytes()
        damaged_output(ref, opts, data, kind, tool == ref)
        mutations(ref, data, args, kind)
        lib.write_bytes(without_sections(data))
        out.unlink(missing_ok=True)
        link(ref, out, [*args, lib])
        exercise(out, b"")
        redirects(ref, data, kind, args, out)
        if i == 0:
            Path("first.so").write_bytes(lib.read_bytes())
        for mode in ["--compare-tls", "--compare-unwind"]:
            run(ref, mode, lib, *opts)
            run(ref, mode, out, *args, "first.so", "--against", lib)


PRIVATE = """
extern __attribute__((visibility("hidden"))) __thread long s5_local, s5_zero;
long *MODEL_local(void) { return &s5_local; }
long *MODEL_zero(void) { return &s5_zero; }
long MODEL_both(void) { return s5_local + s5_zero; }
"""


def private_rewrite(ref, data, opts):
    # GNU ld can share an IE slot with a relaxed TLSDESC. Other
    # outputs retain the two-word descriptor. Follow each destination.
    src = Path("desc.o").read_bytes()
    sec = sections(data)
    symbols, length = sec[".dynsym"]

    def operand(name):
        [value] = [struct.unpack_from("<Q", data, symbols+24*i+8)[0] for i in range(length//24)
                   if symbol_name(data, sec, i, True) == name.encode()]
        [off] = [r[1] for r in rela_entries(src, sections(src), ".rela.text."+name) if r[2] == 34]
        pc = value+off
        p = at(data, pc)
        require((data[p-3:p], data[p+4:p+6]) in [
            (bytes.fromhex("488b05"), bytes.fromhex("6690")),
            (bytes.fromhex("488d05"), bytes.fromhex("ff10"))], "invalid private TLSDESC rewrite")
        return pc, pc+4+struct.unpack_from("<i", data, p)[0]

    pc, home = operand("desc_local")
    _, other = operand("desc_zero")
    require(home != other, "expected distinct static targets")
    p = at(data, pc)
    for a, body in [(p-2, b"\x8a"), (p+4, b"\xcc"), (p+5, b"\x91"),
                    (p, struct.pack("<i", other-pc-4))]:
        bad = without_sections(data)
        bad[a:a+len(body)] = body
        Path("bad-code.so").write_bytes(bad)
        run(ref, "--compare-tls", "bad-code.so", *opts, failure="different private static TLS access")


def live(ref, tools, root, clang):
    flags = ["-ffunction-sections", "-fdata-sections"]
    build("gcc", "vars.o", [], "__thread long s5_x = 42; __thread long s5_y;")
    build("gcc", "override.o", [], "__thread long s5_local = 91; __thread long s5_zero = 92;")
    for name, obj in [("tls.so", "vars.o"), ("override.so", "override.o")]:
        link(ref, name, ["-shared", "-soname", name, obj])
    build("gcc", "data.o", [*flags, "-fplt"], DATA)
    build(clang, "use.o", [*flags, "-fno-plt"], USE)
    for tag, cc, model in [("ie", clang, "-ftls-model=initial-exec"),
                           ("desc", "gcc", "-mtls-dialect=gnu2")]:
        build(cc, tag+".o", [*flags, model], (SLOTS + PRIVATE).replace("MODEL", tag))
    objects = ["data.o", "use.o", "ie.o", "desc.o"]
    opts = [*OPTIONS, *objects, "tls.so"]
    for i, tool in enumerate([ref, *tools]):
        out = Path(f"live-{i}.so")
        if tool == ref:
            link(ref, out, opts)
        else:
            run(tool, "-o", out, "--eh-frame-hdr", *opts, INTERP)
        for mode in ["--compare-tls", "--compare-unwind"]:
            run(ref, mode, out, *opts)
        private_rewrite(ref, out.read_bytes(), opts)
        preload = f"{Path('override.so').resolve()}:{out.resolve()}"
        trace = run("env", f"LD_LIBRARY_PATH={root}", f"LD_PRELOAD={preload}",
                    sys.executable, Path(__file__).resolve(), "--observe", out.resolve())
        if tool != ref:
            continue
        args = [ref.with_name("DynTlsLocalReplay"), out, "trace", *objects]
        Path("trace").write_text(trace)
        run(*args)
        rows = trace.splitlines()
        words = list(map(int, rows[1].split()))
        data = out.read_bytes()
        sec = sections(data)
        for kind in [18, 36]:
            site = next(r[1] for r in rela_entries(data, sec, ".rela.dyn")
                        if r[2] == kind and r[3] == 0)
            changed = words.copy()
            changed[words.index(site) + (2 if kind == 36 else 1)] ^= 1
            rows[1] = " ".join(map(str, changed))
            Path("trace").write_text("\n".join(rows)+"\n")
            run(*args, failure="loaded TLS cells")


def mixed_binding(ref, tools, tag, flags):
    # One reference uses IE. GNU ld can share that cell with a
    # descriptor or a GD lookup that the other linkers keep intact.
    decl = '__attribute__((visibility("hidden"))) __thread int state'
    build("gcc", "first.o", flags, decl+" = 17; int *hit(void) { return &state; }")
    build("gcc", "same.o", ["-ftls-model=initial-exec"],
          "extern "+decl+"; int *other(void) { return &state; }")
    build("gcc", "caller.o", ["-fPIE"], """
int *hit(void);
int *other(void);
int main(void) { *hit() += 25; return *other(); }
""")
    opts = ["-shared", "-soname", "pair.so", "first.o", "same.o"]
    args = ["-rpath", "$ORIGIN", *ARGS, "caller.o"]
    src = Path("first.o").read_bytes()
    [f] = [r[1] for r in rela_entries(src, sections(src), ".rela.text") if r[2] in (19, 34)]
    lib = Path("pair.so")
    first = Path(tag+"-reference.so")
    descriptor = tag == "desc"
    for i, tool in enumerate([ref, *tools]):
        lib.unlink(missing_ok=True)
        if tool == ref:
            link(ref, lib, opts)
        else:
            run(tool, "-o", lib, "--eh-frame-hdr", *opts, *([] if descriptor else [INTERP]))
        data = lib.read_bytes()
        sec = sections(data)
        names, length = sec[".dynsym"]
        [entry] = [struct.unpack_from("<Q", data, names+24*j+8)[0] for j in range(length//24)
                   if symbol_name(data, sec, j, True) == b"hit"]
        pc = at(data, entry+f)
        lib.write_bytes(without_sections(data))
        if tool == ref:
            first.write_bytes(lib.read_bytes())
        exe = Path(f"caller-{tag}-{i}")
        link(ref, exe, [*args, lib])
        exercise(exe, b"")
        for mode in ["--compare-tls", "--compare-unwind"]:
            run(ref, mode, lib, *opts)
            run(ref, mode, exe, *args, first, "--against", lib)
            run(ref, mode, exe, *args, lib, "--against", first)
        for off in ([pc-3, pc, pc+4, pc+5] if descriptor else [pc-4, pc, pc+7, pc+8]):
            bad = without_sections(data)
            bad[off] ^= 1
            Path("wrong-pair.so").write_bytes(bad)
            for mode in ["--compare-tls", "--compare-unwind"]:
                run(ref, mode, "wrong-pair.so", *opts, failure="uncaught exception")
            run(ref, "--compare-tls", exe, *args, first, "--against", "wrong-pair.so",
                failure="different private TLS dependency")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--clang", default="clang")
    args = parser.parse_args()
    ref = args.ref.resolve()
    tools = ["ld.bfd"] + ([args.bald.resolve()] if args.bald else [])
    with tempfile.TemporaryDirectory() as root, chdir(root):
        for tag, flags in [("gd", ["-O0", "-fplt"]), ("got", ["-O0", "-fno-plt"]),
                           ("desc", ["-mtls-dialect=gnu2"])]:
            mixed_binding(ref, tools, tag, flags)
        live(ref, tools, root, args.clang)
        for cc in ["gcc", args.clang]:
            providers(ref, tools, cc, "-ftls-model=initial-exec", 18)
            probe = subprocess.run([cc, "-mtls-dialect=gnu2", "-x", "c", "-c", "-o", "/dev/null", "-"],
                                   input=b"", capture_output=True)
            if probe.returncode == 0:
                providers(ref, tools, cc, "-mtls-dialect=gnu2", 36)
    print("Private TLS dependency offsets, descriptors, stripped libraries and pthreads passed")


if __name__ == "__main__":
    if sys.argv[1:2] == ["--observe"]:
        observe(Path(sys.argv[2]), preload=True, private=True)
    else:
        main()
