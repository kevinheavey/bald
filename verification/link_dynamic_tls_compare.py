"""Compare TLS callers by symbol and instruction across independent DSO layouts."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import sys
import tempfile

from link_dynamic import sections
from link_dynamic_objects import link
from link_dynamic_tls_indirect import build, HELPER
from link_reference_tools import (
    at, compare_file, compare_linked, refuse_linked, rela_entries, require, run, symbol_name,
)


SOURCE = """
extern __thread long x, y;
long *MODEL_x(void) { return &x; }
long *MODEL_y(void) { return &y; }
long MODEL_sum(void) { return x + y; }
"""
PROBE = """
from concurrent.futures import ThreadPoolExecutor
import ctypes as c
import sys
import threading

lib = c.CDLL(sys.argv[1])
initial = int(sys.argv[2])
calls = [[getattr(lib, model+'_'+name) for model in sys.argv[3:]] for name in ('x','y','sum')]
for call in calls[0]+calls[1]:
    call.restype = c.c_void_p
barrier = threading.Barrier(3, timeout=10)
def worker(n):
    x, y, sums = [[f() for f in group] for group in calls]
    if len(set(x)) != 1 or len(set(y)) != 1 or x == y or set(sums) != {initial}:
        raise ValueError('wrong initial TLS access')
    barrier.wait()
    c.c_long.from_address(x[0]).value += n
    c.c_long.from_address(y[-1]).value = 2*n
    barrier.wait()
    if {f() for f in calls[2]} != {initial+3*n}:
        raise ValueError('wrong TLS update')
    return x[0],y[0]
with ThreadPoolExecutor(max_workers=3) as pool:
    if len({p for pair in pool.map(worker,[3,5,7]) for p in pair}) != 6:
        raise ValueError('addresses alias')
"""
FLAGS = ["-z", "now", "-z", "relro", "-shared", "-soname", "compare.so"]


def evidence(image):
    sec = sections(image)
    table, size = sec[".dynsym"]
    syms = {symbol_name(image, sec, i, True): (i, table+24*i) for i in range(1, size//24)}
    rows = {}
    for tab in [".rela.dyn", ".rela.plt"]:
        if tab in sec:
            for pos, site, k, idx, _ in rela_entries(image, sec, tab):
                name = symbol_name(image, sec, idx, True)
                rows[name, k] = (pos, site)
    return syms, rows


def corrupt(ref, image, args):
    syms, rows = evidence(image)
    sec = sections(image)

    def bad(p, fmt="B", value=None):
        data = bytearray(image)
        if value is None:
            data[p] ^= 1
        else:
            struct.pack_into("<"+fmt, data, p, value)
        Path("bad.so").write_bytes(data)
        refuse_linked(ref, "bad.so")

    def body(name):
        addr, size = struct.unpack_from("<QQ", image, syms[name][1]+8)
        return at(image, addr), size, addr

    p, size, addr = body(b"gd_x")
    bad(p+size-1)
    bad(syms[b"gd_x"][1]+16)
    if ".gnu.version" in sec:
        bad(sec[".gnu.version"][0]+2*syms[b"gd_x"][0], "H", 0x8001)
    # Redirect the access to a different, otherwise valid TLS tuple.
    seq = image[p:p+size]
    lead = seq.find(b"\x66\x48\x8d\x3d")
    if lead >= 0:
        # GNU ld keeps the name of the helper even if it relaxed every call.
        if HELPER in syms and ".gnu.version" in sec:
            bad(sec[".gnu.version"][0]+2*syms[HELPER][0], "H", 1)
        bad(p+lead+2)
        bad(p+lead+12)
        k, field = 16, lead+4
    else:
        k, field = 18, seq.index(b"\x64\x48\x8b\x04\x25")+12
        bad(p+field-5)
    bad(p+field, "i", rows[b"y", k][1]-(addr+field+4))
    row = rows[b"x", k][0]
    bad(row+12, "I", syms[b"y"][0])
    if k == 18:
        bad(row+16)
    if (b"x", 36) in rows:
        # A word in the tail of a TLSDESC overlaps the full 16-byte write.
        bad(row, "Q", rows[b"x", 36][1]+8)
        bad(rows[b"x", 36][0]+8)
    if b"desc_y" in syms:
        p, size, _ = body(b"desc_y")
        seq = image[p:p+size]
        off = max(seq.find(b"\x48\x8d\x05"), seq.find(b"\x48\x8b\x05"))
        require(off >= 0, "missing descriptor sequence")
        bad(p+off+7)
    if b"ind_x" in syms:
        p, size, _ = body(b"ind_x")
        off = image[p:p+size].find(b"\x66\x48\xff\x15")
        if off >= 0:
            bad(p+off+4)


def exercise(ref, loader, tools, clang, protection):
    with tempfile.TemporaryDirectory() as root, chdir(root):
        for n, src in [("one", "__thread long x = 42;"), ("two", "__thread long x = 73, y;")]:
            build("gcc", n+".o", [], src)
            link(ref, n+".so", ["-shared", "-soname", n+".so", n+".o"])
        flags = ["-ffunction-sections", "-fdata-sections", "-fcf-protection="+protection]
        for model, cc, extra in [("gd", "gcc", ["-fplt"]), ("ind", clang, ["-fno-plt"]),
                                 ("ie", "gcc", ["-ftls-model=initial-exec"]),
                                 ("desc", "gcc", ["-mtls-dialect=gnu2"])]:
            build(cc, model+".o", [*flags, *extra], SOURCE.replace("MODEL", model))
        cases = [["gd", "ie", "desc", "ind"], ["gd", "ind", "desc"], ["gd", "desc"], ["gd"]]
        for i, models in enumerate(cases):
            objects = [m+".o" for m in models]
            libs = ["one.so", "two.so"] if i != 1 else ["two.so", "one.so"]
            # GNU ld reserves the descriptor trampoline after the ordinary PLT
            # slot when both GD calls and TLSDESC use lazy binding.
            flags = ["-z", "lazy", *FLAGS[2:]] if i == 2 else FLAGS
            options = [*flags, *objects, *libs]
            for tool in tools:
                out = Path(f"out-{i}-{Path(tool).name}.so")
                if tool == ref:
                    link(ref, out, options)
                else:
                    run(tool, "-o", out, "--eh-frame-hdr", "--hash-style=gnu", *flags,
                        *reversed(objects), *libs, loader)
                compare_linked(ref, out)
                run("env", f"LD_LIBRARY_PATH={root}", f"LD_PRELOAD={out.resolve()}",
                    sys.executable, "-c", PROBE, out.resolve(), "73" if i == 1 else "42", *models)
                if i == 0:
                    corrupt(ref, out.read_bytes(), options)
                    compare_file(ref, out, *FLAGS, *objects, *reversed(libs),
                                 failure="link-reference: different libraries")
                if i == 1 and tool == "ld.bfd":
                    # GNU ld groups descriptors with PLT requests.
                    corrupt(ref, out.read_bytes(), options)
        # Nothing named the library that defines the version of __tls_get_addr.
        run("ld.bfd", "-o", "unversioned.so", *options)
        compare_file(ref, "unversioned.so", *options, loader, failure="link-reference: different libraries")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--loader", type=Path, default=Path("/lib64/ld-linux-x86-64.so.2"))
    args = parser.parse_args()
    ref = args.ref.resolve()
    loader = args.loader.resolve()
    tools = [ref, "ld.bfd"] + ([args.bald.resolve()] if args.bald else [])
    for protection in ["none", "full"]:
        exercise(ref, loader, tools, args.clang, protection)
    print("TLS caller comparison passed across changed layouts, access rewrites and damaged images")


if __name__ == "__main__":
    main()
