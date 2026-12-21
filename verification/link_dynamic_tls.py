"""Check glibc's dynamic TLS allocation with Lean-built shared libraries."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import sys
import tempfile

from link_dynamic import sections
from link_reference import require, run
from link_reference_tls import tls_header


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


def verify(ref, bald, case, declarations, expected):
    obj = case+".o"
    run("gcc", "-fPIC", "-c", "-x", "c", "-o", obj, "-", source=declarations)
    args = ["-shared", "-soname", "vars.so", obj]
    for linker in [ref, "ld.bfd"] + ([bald] if bald else []):
        out = Path(case+"-"+Path(linker).name+".so")
        run(linker, "-o", out, *args)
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    args = parser.parse_args()
    ref = args.ref.resolve()
    bald = args.bald.resolve() if args.bald else None
    with tempfile.TemporaryDirectory() as root, chdir(root):
        x = "__thread int x = 42;"
        y = "__thread int y __attribute__((aligned(64)));"
        verify(ref, bald, "init", x, ["x,42,4"])
        verify(ref, bald, "zero", y, ["y,0,64"])
        verify(ref, bald, "mixed", y+x, ["x,42,4", "y,0,64"])
        for extra, reason in [(["--version", "V1", "mixed.o"], "unversioned leaf"),
                              (["mixed.o", "init-"+ref.name+".repeat"], "unversioned leaf")]:
            run(ref, "-o", "refused.so", "-shared", "-soname", "bad.so", *extra, failure=reason)
            require(not Path("refused.so").exists(), "published invalid provider")
    print("Lean TLS providers passed dlopen, global-dynamic, thread and mutation checks")


if __name__ == "__main__":
    main()
