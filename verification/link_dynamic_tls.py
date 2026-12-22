"""Check glibc's dynamic TLS allocation with Lean-built shared libraries."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import sys
import tempfile

from link_dynamic import sections
from link_dynamic_needed import needed
from link_reference import require, run
from link_reference_frame_audit import without_sections
from link_reference_tls import tls_header
from link_reference_tools import symbol_name


# The workers exist before dlopen. All thread blocks must be live at
# once so a reused heap allocation cannot hide missing isolation.
PROBE = """
import ctypes as c
import concurrent.futures as futures
import sys
import threading

def require(ok):
    if not ok:
        raise RuntimeError("dynamic TLS mismatch")

ready = threading.Barrier(3, timeout=5)
go = threading.Barrier(3, timeout=5)
done = threading.Barrier(3, timeout=5)

def probe(n):
    ready.wait()
    go.wait()
    values = [c.c_int.in_dll(lib, name) for name, _, _ in expected]
    for obj, (_, value, align) in zip(values, expected):
        require(obj.value == value and c.addressof(obj) % align == 0)
        obj.value += n
    done.wait()
    for obj, (name, value, _) in zip(values, expected):
        require(c.c_int.in_dll(lib, name).value == value+n)
    if consumer is not None:
        require(consumer.read_tls() == 42+2*n)
    return [c.addressof(x) for x in values]

with futures.ThreadPoolExecutor(max_workers=2) as pool:
    tasks = [pool.submit(probe, n) for n in (1, 2)]
    ready.wait()
    lib = c.CDLL(sys.argv[1])
    expected = [(a, int(b), int(d)) for a,b,d in (s.split(",") for s in sys.argv[2:])]
    consumer = c.CDLL("./consumer.so") if len(expected) == 2 else None
    main = [c.c_int.in_dll(lib, name) for name, _, _ in expected]
    go.wait()
    done.wait()
    for obj, (_, value, _) in zip(main, expected):
        require(obj.value == value)
    for addresses in zip([c.addressof(x) for x in main], *(t.result() for t in tasks)):
        require(len(set(addresses)) == 3)
"""


def compare(ref, out, args):
    run(ref, "--compare-tls", out, *args)
    data = out.read_bytes()
    Path("stripped.so").write_bytes(without_sections(data))
    run(ref, "--compare-tls", "stripped.so", *args)
    sec = sections(data)
    start, size = sec[".dynsym"]
    # Keep a positive extent within the template and the same hash.
    bad = bytearray(data)
    struct.pack_into("<Q", bad, start+24+16, 3)
    Path("wrong.so").write_bytes(without_sections(bad))
    run(ref, "--compare-tls", "wrong.so", *args, failure="different TLS export or offset")
    if size >= 72:
        bad = bytearray(data)
        a, b = start+32, start+56
        bad[a:a+8], bad[b:b+8] = bad[b:b+8], bad[a:a+8]
        Path("wrong.so").write_bytes(bad)
        run(ref, "--compare-tls", "wrong.so", *args, failure="different TLS export or offset")


def verify(ref, bald, case, declarations, expected):
    obj = case+".o"
    run("gcc", "-fPIC", "-c", "-x", "c", "-o", obj, "-", source=declarations)
    args = ["-shared", "-soname", "vars.so", obj]
    for linker in [ref, "ld.bfd"] + ([bald] if bald else []):
        out = Path(case+"-"+Path(linker).name+".so")
        run(linker, "-o", out, *args)
        compare(ref, out, args)
        if len(expected) == 2:
            run("gcc", "-shared", "-fPIC", "-nostdlib", "-o", "consumer.so", "-x", "c", "-",
                "-x", "none", out, source="""
                extern __thread int x, y;
                int read_tls(void) { return x+y; }
            """)
            require("R_X86_64_DTPMOD64" in run("readelf", "-Wr", "consumer.so"), "expected GD")
        run(sys.executable, "-c", PROBE, out.resolve(), *expected)
        if linker != ref:
            continue
        run(ref, "--check", out, *args)
        data = out.read_bytes()
        copy = out.with_suffix(".repeat")
        run(ref, "-o", copy, *args)
        require(data == copy.read_bytes(), "unstable TLS module")
        ph, start, size, length, align = tls_header(data)
        require((size, length, align) == {
            "init": (4, 4, 4), "zero": (0, 4, 64), "mixed": (4, 68, 64),
        }[case], "unexpected TLS extent")
        sec = sections(data)
        for pos in [ph, ph+4, ph+16, ph+32, ph+40, ph+48, sec[".dynsym"][0]+32,
                    sec[".gnu.hash"][0]+28, sec[".hash"][0]+8, *([start] if size else [])]:
            bad = bytearray(data)
            bad[pos] ^= 1
            Path("bad.so").write_bytes(bad)
            run(ref, "--check", "bad.so", *args, failure="uncaught exception")
            run(ref, "--compare-tls", "bad.so", *args, failure="uncaught exception")


def packed(ref, bald, clang):
    sources = [
        ("a", "gcc", """
            __thread int first = 11;
            __thread int other = 13;
            __thread int spare __attribute__((aligned(64)));
        """),
        ("b", clang, """
            __thread int wide __attribute__((aligned(128))) = 31;
            __thread int scratch;
            __thread int last __attribute__((aligned(256)));
        """),
        ("c", "gcc", "__thread int gap __attribute__((aligned(16)));"),
    ]
    expected = ["first,11,4", "other,13,4", "spare,0,64", "wide,31,128",
                "scratch,0,4", "last,0,256", "gap,0,16"]
    for name, cc, body in sources:
        run(cc, "-c", "-fPIC", "-fdata-sections", "-x", "c", "-o", name+".o", "-", source=body)
    for k, order in enumerate([["a.o", "b.o", "c.o"], ["c.o", "b.o", "a.o"]]):
        style = "gnu" if k else "sysv"
        args = ["-z", "relro", "--hash-style="+style, "-shared", "-soname", "many.so", *order]
        for linker in [ref, "ld.bfd"] + ([bald] if bald else []):
            out = Path(f"many-{k}-{Path(linker).name}.so")
            run(linker, "-o", out, *args)
            compare(ref, out, args)
            run(sys.executable, "-c", PROBE, out.resolve(), *expected)
            if linker != ref:
                continue
            run(ref, "--check", out, *args)
            data = out.read_bytes()
            sec = sections(data)
            ph, start, size, length, align = tls_header(data)
            require((size, length, align) == [(132, 532, 256), (12, 580, 256)][k],
                    ("wrong packed extent", size, length, align))
            syms, n = sec[".dynsym"]
            require(n == (1+len(expected))*24, "wrong export count")
            image = bytearray(data[start:start+size])+bytearray(length-size)
            offsets = {}
            for i in range(1, n//24):
                info, vis, idx, value, width = struct.unpack_from("<BBHQQ", data, syms+24*i+4)
                require((info, vis, width) == (0x16, 0, 4) and idx, "invalid TLS definition")
                offsets[symbol_name(data, sec, i, True).decode()] = value
            for spec in expected:
                name, value, alignment = spec.split(",")
                pos = offsets[name]
                require(pos%int(alignment) == 0 and struct.unpack_from("<I", image, pos)[0] == int(value),
                        "wrong packed value or alignment")
                struct.pack_into("<I", image, pos, 0)
            require(not any(image) and len(set(offsets.values())) == len(expected),
                    "nonzero padding or aliased definitions")
            for pos in [ph+40, syms+32, syms+n-16, start+size-1, start+8]:
                broken = bytearray(data)
                broken[pos] ^= 1
                Path("bad.so").write_bytes(broken)
                run(ref, "--check", "bad.so", *args, failure="uncaught exception")
                run(ref, "--compare-tls", "bad.so", *args, failure="uncaught exception")
            run(ref, "--check", out, *args[:-3], *reversed(order), failure="uncaught exception")
            run(ref, "--compare-tls", out, *args[:-3], *reversed(order), failure="uncaught exception")
    run(ref, "-o", "duplicate.so", "-shared", "-soname", "bad.so", "a.o", "b.o", "a.o",
        failure="duplicate TLS exports")
    require(not Path("duplicate.so").exists(), "published duplicate TLS definitions")


def dependencies(ref):
    # A direct TLS dependency selects the mixed-module path. The
    # regular object's definition of x still gets its own TLS slot.
    provider = Path("init-" + ref.name + ".repeat")
    args = ["-shared", "-soname", "also.so", "mixed.o", provider]
    out = Path("also.so")
    run(ref, "-o", out, *args)
    run(ref, "--check", out, *args)
    run(ref, "--compare-tls", out, *args)
    require(needed(out) == ["vars.so"], "wrong direct TLS dependency")
    require(tls_header(out.read_bytes())[2:] == (4, 68, 64), "wrong local TLS template")
    run(sys.executable, "-c", """
import ctypes as c
import sys

provider = c.CDLL(sys.argv[1])
local = c.CDLL(sys.argv[2])
other = c.c_int.in_dll(provider, "x")
x = c.c_int.in_dll(local, "x")
y = c.c_int.in_dll(local, "y")
if (other.value, x.value, y.value) != (42, 42, 0) or c.addressof(y) - c.addressof(x) != 64:
    raise RuntimeError("invalid local TLS offsets or contents")
x.value = 7
if other.value != 42:
    raise RuntimeError("aliased TLS definitions")
""", provider.resolve(), out.resolve())
    # A version or a plain dependency still cannot use the leaf profile.
    run("gcc", "-fPIC", "-c", "-x", "c", "-o", "plain.o", "-", source="int value = 1;")
    run(ref, "-o", "plain.so", "-shared", "-soname", "plain.so", "plain.o")
    for extra in [["--version", "V1", "mixed.o"], ["mixed.o", "plain.so"]]:
        run(ref, "-o", "refused.so", "-shared", "-soname", "bad.so", *extra, failure="unversioned leaf")
        require(not Path("refused.so").exists(), "published invalid provider")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--clang", default="clang")
    args = parser.parse_args()
    ref = args.ref.resolve()
    bald = args.bald.resolve() if args.bald else None
    with tempfile.TemporaryDirectory() as root, chdir(root):
        packed(ref, bald, args.clang)
        x = "__thread int x = 42;"
        y = "__thread int y __attribute__((aligned(64)));"
        verify(ref, bald, "init", x, ["x,42,4"])
        verify(ref, bald, "zero", y, ["y,0,64"])
        verify(ref, bald, "mixed", y+x, ["x,42,4", "y,0,64"])
        dependencies(ref)
        run(ref, "--compare-tls", "init-ld.bfd.so", "-shared", "-soname", "vars.so",
            "init.o", "--against", "zero-ld.bfd.so", failure="leaf TLS modules have no dependencies")
    print("Lean TLS providers passed dlopen, global-dynamic, thread and mutation checks")


if __name__ == "__main__":
    main()
