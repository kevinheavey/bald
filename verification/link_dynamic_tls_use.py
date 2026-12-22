"""Link both sides of x86-64 GD, IE and descriptor TLS access with Lean."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import sys
import tempfile

from link_dynamic import sections
from link_libc import INTERP
from link_reference_frame_audit import without_sections
from link_reference_tools import assemble, at, rela_entries, require, run, symbol_name


SOURCE = """
extern __thread int x, y;
int read_tls(void) { return x+y; }
int *addr_tls(void) { return &x; }
void update(int v) { y += v; }
"""

# Three access models for x in a single object. Keep the IE and descriptor
# requests distinct even when they use the same dynamic symbol.
MIXED = """
.text
.globl addr_tls, read_tls, update, desc_x
.type addr_tls,@function
.type read_tls,@function
.type update,@function
.type desc_x,@function
addr_tls:
    sub $8,%rsp
    data16 leaq x@tlsgd(%rip),%rdi
    .word 0x6666
    rex64
    call __tls_get_addr@PLT
    add $8,%rsp
    ret
read_tls:
    mov x@gottpoff(%rip),%r11
    mov y@gottpoff(%rip),%rdx
    mov %fs:(%r11),%eax
    add %fs:(%rdx),%eax
    ret
update:
    sub $8,%rsp
    lea y@tlsdesc(%rip),%rax
    call *y@tlscall(%rax)
    add %edi,%fs:(%rax)
    add $8,%rsp
    ret
desc_x:
    sub $8,%rsp
    lea x@tlsdesc(%rip),%rax
    call *x@tlscall(%rax)
    add %fs:0,%rax
    add $8,%rsp
    ret
"""

# Existing threads and the main thread call the same library. Keep every
# block live across the second check and compare actual object addresses.
PROBE = """
import concurrent.futures
import ctypes as c
import os
import sys
import threading
import _ctypes

def require(ok):
    if not ok:
        raise AssertionError("incorrect TLS binding or thread state")

barrier = threading.Barrier(3, timeout=10)

def visit(n):
    barrier.wait()
    barrier.wait()
    a = c.c_int.in_dll(lib, "x")
    b = c.c_int.in_dll(lib, "y")
    require(c.addressof(a) == lib.addr_tls())
    if mixed:
        require(lib.desc_x() == lib.addr_tls())
    require((a.value,b.value,lib.read_tls()) == (initial,0,initial))
    a.value += n
    lib.update(n)
    barrier.wait()
    require((a.value,b.value,lib.read_tls()) == (initial+n,n,initial+2*n))
    return lib.addr_tls()

with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
    workers = [pool.submit(visit,n) for n in (1,2)]
    barrier.wait()
    initial, mixed = int(sys.argv[2]), int(sys.argv[3])
    # CDLL normally forces immediate binding on POSIX.
    handle = _ctypes.dlopen(sys.argv[1], os.RTLD_LAZY | os.RTLD_LOCAL)
    lib = c.CDLL(None, handle=handle)
    lib.addr_tls.restype = c.c_void_p
    if mixed:
        lib.desc_x.restype = c.c_void_p
    barrier.wait()
    main = lib.addr_tls()
    require(lib.read_tls() == initial)
    barrier.wait()
    addresses = {main,*(w.result() for w in workers)}
    require(len(addresses) == 3 and lib.read_tls() == initial)
"""


def inspect(ref, output, obj, args):
    image = output.read_bytes()
    source = Path(obj).read_bytes()
    inp, out = sections(source), sections(image)
    got, size = out[".got"]
    require(image[got:got+size] == bytes(size), "unexpected TLS GOT initializer")
    changes = [got, out[".dynsym"][0]+24, out[".dynamic"][0]+8]
    slots = {}
    for p, site, kind, idx, a in rela_entries(image, out, ".rela.dyn"):
        name = symbol_name(image, out, idx, True)
        require(kind in [16, 17, 18, 36] and a == 0 and got <= site < got+size, "unexpected row")
        require((name, kind) not in slots, "duplicate relocation")
        slots[name, kind] = site
        changes.extend([p, p+8, p+12, p+16])
    needed = set()
    for _, off, kind, idx, _ in rela_entries(source, inp, ".rela.text"):
        if kind in [4, 35]:
            continue
        name = symbol_name(source, inp, idx, False)
        target = {19: 16, 22: 18, 34: 36}[kind]
        needed.add((name, target))
        p = out[".text"][0]+off
        delta, = struct.unpack_from("<i", image, p)
        require(p+4+delta == slots[name, target], "wrong RIP-relative slot")
        if kind == 19:
            require(slots[name, 17] == slots[name, 16]+8, "split GD pair")
            needed.add((name, 17))
            changes.append(p+8)
        changes.append(p)
    require(set(slots) == needed, "missing or unused TLS relocation")
    require(size == sum(16 if kind == 36 else 8 for _, kind in needed), "wrong slot allocation")
    if any(kind == 16 for _, kind in needed):
        require(out[".rela.plt"][1] == 24, "repeated resolver slot")
        require("__tls_get_addr@GLIBC_2.3" in run("readelf", "-Wr", output), "wrong resolver")
        changes.append(out[".got.plt"][0]+24)
    ie = any(kind == 18 for _, kind in needed)
    require(("STATIC_TLS" in run("readelf", "-Wd", output)) == ie, "wrong DF_STATIC_TLS")
    for p in changes:
        bad = bytearray(image)
        bad[p] ^= 1
        Path("damaged").write_bytes(bad)
        run(ref, "--check", "damaged", *args, failure="uncaught exception")


def corrupted_inputs(ref, obj, libs):
    data = Path(obj).read_bytes()
    sec = sections(data)
    changes = []
    for p, off, kind, idx, _ in rela_entries(data, sec, ".rela.text"):
        changes.extend([p, p+8, p+16])
        if kind in [4, 19, 22, 34]:
            changes.append(sec[".text"][0]+off-1)
        if kind == 35:
            changes.extend([p+12, sec[".text"][0]+off])
        if kind in [19, 22, 34]:
            changes.append(sec[".symtab"][0]+24*idx+4)
    for p in set(changes):
        bad = bytearray(data)
        bad[p] ^= 1
        Path("damaged.o").write_bytes(bad)
        run(ref, "-o", "invalid", "-shared", "-soname", "bad.so", "damaged.o", *libs,
            failure="uncaught exception")
        require(not Path("invalid").exists(), "published malformed TLS access")


def compare_library(ref, tool, out, args, *, flags=(), policy=(), framed=True):
    # Only consumers with a GD/LD call need a versioned resolver.
    inputs = args if tool == ref else ["--eh-frame-hdr", *args, "--as-needed", INTERP]
    run(tool, *flags, "-o", out, *inputs)
    run(ref, *policy, "--compare-tls", out, *args)
    if framed:
        run(ref, *policy, "--compare-unwind", out, *args)


def unsized(ref, out, args):
    data = out.read_bytes()
    sec = sections(data)
    start, size = sec[".dynsym"]
    symbols = {symbol_name(data, sec, i, True): start+24*i for i in range(1, size//24)}
    addr = symbols[b"addr_tls"]
    pc, extent = struct.unpack_from("<QQ", data, addr+8)
    end, = struct.unpack_from("<Q", data, symbols[b"read_tls"]+8)
    require(extent == 0 and data[at(data, end-1)] == 0xc3 and end > pc, "expected unsized caller")
    Path("stripped.so").write_bytes(without_sections(data))
    run(ref, "--compare-tls", "stripped.so", *args)
    # Keep the static symbol intact. Neither a changed public entry nor
    # a changed final instruction may pass using the inferred extent.
    for pos in [addr+8, addr+16, at(data, end-1)]:
        bad = bytearray(data)
        bad[pos] ^= 1
        Path("bad.so").write_bytes(bad)
        run(ref, "--compare-tls", "bad.so", *args, failure="uncaught exception")


def compare(ref, tools, name, obj, libs, initial):
    for tool in tools:
        out = Path(f"{name}-{Path(tool).name}.so")
        args = ["-shared", "-soname", "read.so", obj, *libs]
        compare_library(ref, tool, out, args, framed=obj != "mixed.o")
        if obj == "mixed.o":
            unsized(ref, out, args)
        if tool == ref:
            run(ref, "--check", out, *args)
            run(ref, "-o", name+".repeat", *args)
            require(out.read_bytes() == Path(name+".repeat").read_bytes(), "nondeterministic consumer")
            inspect(ref, out, obj, args)
            if name == "mixed":
                eager = ["-z", "now", "-rpath", "$ORIGIN", *args]
                run(ref, "-o", "eager.so", *eager)
                run(ref, "--check", "eager.so", *eager)
                unsized(ref, Path("eager.so"), eager)
                # A zero-sized caller still has to meet the strict eager policy.
                run(ref, "--compare-tls", out, *eager, failure="eagerly bound")
                run(ref, "--check", "eager.so", "-z", "now", *args, failure="wrong TLS consumer publication")
                run(ref, "--check", "eager.so", *args, failure="uncaught exception")
                tags = run("readelf", "-Wd", "eager.so")
                require(tags.count("(FLAGS)") == 1 and "BIND_NOW" in tags and "STATIC_TLS" in tags,
                        "DF_STATIC_TLS and DF_BIND_NOW must share one flags word")
                run("env", "-u", "LD_LIBRARY_PATH", sys.executable, "-c", PROBE,
                    "./eager.so", str(initial), "1")
            if len(libs) > 1:
                run(ref, "--check", out, *args[:4], *reversed(libs), failure="uncaught exception")
        for env in [[], ["LD_BIND_NOW=1"]]:
            run("env", f"LD_LIBRARY_PATH={Path.cwd()}", *env, sys.executable, "-c", PROBE,
                str(out.resolve()), str(initial), str(int(obj == "mixed.o")))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    args = parser.parse_args()
    ref = args.ref.resolve()
    tools = [ref, "ld.bfd"] + ([args.bald.resolve()] if args.bald else [])
    with tempfile.TemporaryDirectory() as root, chdir(root):
        for name, value in [("first", 37), ("second", 73)]:
            source = f"__thread int x={value}; __thread int y __attribute__((aligned(64)));"
            run("gcc", "-fPIC", "-x", "c", "-c", "-o", name+".o", "-", source=source)
            run(ref, "-o", name+".so", "-shared", "-soname", name+".so", name+".o")
        for model, flags in [("gd", "-mtls-dialect=gnu"), ("ie", "-ftls-model=initial-exec"),
                             ("desc", "-mtls-dialect=gnu2")]:
            obj = model+".o"
            run("gcc", "-O2", "-fPIC", "-fasynchronous-unwind-tables", flags,
                "-x", "c", "-c", "-o", obj, "-", source=SOURCE)
            compare(ref, tools, model, obj, ["first.so"], 37)
        for tool in tools[1:]:
            name = Path(tool).name
            lib = name+"-vars.so"
            run(tool, "-shared", "-soname", lib, "first.o", "-o", lib)
            compare(ref, [ref], name+"-provider", "gd.o", [lib], 37)
        obj = assemble("mixed", MIXED)
        compare(ref, tools, "mixed", obj, ["second.so", "first.so"], 73)
        compare(ref, [ref], "reversed", obj, ["first.so", "second.so"], 37)
        split = assemble("split", MIXED+"\n.type mid,@function\n.set mid,addr_tls+8\n")
        run(ref, "--compare-tls", f"mixed-{ref.name}.so", "-shared", "-soname",
            "read.so", split, "second.so", "first.so", failure="outside a bounded input function")
        corrupted_inputs(ref, obj, ["first.so"])
        run(ref, "-o", "invalid", "-shared", "-soname", "bad.so", obj, failure="unresolved TLS")
        run(ref, "-o", "invalid", "-shared", "-soname", "bad.so", obj, "first.so", "first.so",
            failure="repeated TLS SONAME")
    print("Lean GD, IE and descriptor TLS consumers passed slot, thread and mutation checks")


if __name__ == "__main__":
    main()
