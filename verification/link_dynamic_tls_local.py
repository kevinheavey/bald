"""Check x86-64 local-dynamic TLS across private modules in existing threads."""

import argparse
from contextlib import chdir
from pathlib import Path
import shutil
import struct
import sys
import tempfile

from link_dynamic import sections
from link_dynamic_tls_use import compare_library
from link_reference_tls import tls_header
from link_reference_tools import assemble, rela_entries, require, run, symbol_name


SOURCE = """
static __thread volatile int values[2] = {FIRST, VALUE};
static __thread volatile int calls __attribute__((aligned(32))) = COUNT;
int add(int n) {
    values[1] += n;
    return ++calls + values[1];
}
int peek(void) { return values[1] + calls; }
volatile int *where(void) { return &calls; }
"""

# Give all three DSOs the same private names. Keep the returned addresses
# live until all workers have observed their own updates.
PROBE = """
import concurrent.futures
import ctypes as c
import os
import sys
import threading
import _ctypes

barrier = threading.Barrier(3, timeout=10)
def require(ok):
    if not ok:
        raise AssertionError("incorrect module, thread or initializer")

def visit(n):
    barrier.wait()
    barrier.wait()
    pointers = []
    for i, (lib, initial) in enumerate(zip(libs, [40, 0, 46], strict=True)):
        p = lib.where()
        require(p and p % 32 == 0 and lib.peek() == initial)
        require(lib.add(n+i) == initial+n+i+1)
        pointers.append(p)
    barrier.wait()
    for i, (lib, initial) in enumerate(zip(libs, [40, 0, 46], strict=True)):
        require(lib.where() == pointers[i] and lib.peek() == initial+n+i+1)
    return pointers

with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
    workers = [pool.submit(visit,n) for n in (11,22)]
    barrier.wait()
    libs = []
    for path in sys.argv[1:]:
        handle = _ctypes.dlopen(path, os.RTLD_LAZY | os.RTLD_LOCAL)
        lib = c.CDLL(None, handle=handle)
        lib.where.restype = c.c_void_p
        libs.append(lib)
    barrier.wait()
    main = [lib.where() for lib in libs]
    barrier.wait()
    pointers = main + [p for w in workers for p in w.result()]
    require(len(set(pointers)) == 9 and [lib.peek() for lib in libs] == [40, 0, 46])
"""


def inspect(ref, path, obj, args, name):
    image = path.read_bytes()
    sec = sections(image)
    header, start, size, length, align = tls_header(image)
    require(align == 32 and (size == 0) == (name == "zero") and
            (size == length) == (name == "data"), "incorrect TLS extent")
    got, n = sec[".got"]
    require(n == 16 and image[got:got+n] == bytes(16), "expected one zeroed module index")
    [(mod, site, kind, idx, addend)] = rela_entries(image, sec, ".rela.dyn")
    require((site, kind, idx, addend) == (got, 16, 0, 0), "incorrect local DTPMOD64")
    [(jump, _, kind, idx, addend)] = rela_entries(image, sec, ".rela.plt")
    require((kind, idx, addend) == (7, 1, 0) and symbol_name(image, sec, idx, True) == b"__tls_get_addr",
            "wrong resolver slot")
    require("__tls_get_addr@GLIBC_2.3" in run("readelf", "-Wr", path), "wrong resolver version")
    require("STATIC_TLS" not in run("readelf", "-Wd", path), "unexpected static TLS requirement")
    names = {symbol_name(image, sec, i, True) for i in range(1, sec[".dynsym"][1]//24)}
    require(names == {b"add", b"peek", b"where", b"__tls_get_addr"}, "private TLS escaped")
    source = obj.read_bytes()
    changes = [header+32, header+40, header+48, got, got+8, mod, mod+8, mod+12, mod+16,
               jump+12, sec[".eh_frame_hdr"][0]+8, sec[".gnu.version"][0]+2]
    if size:
        changes.append(start+4)
    for _, off, kind, _, _ in rela_entries(source, sections(source), ".rela.text"):
        p = sec[".text"][0]+off
        field, = struct.unpack_from("<i", image, p)
        if kind == 20:
            require(p+4+field == got, "lookups do not share the module index")
        elif kind == 21:
            require(0 <= field < length, "offset lies outside this module")
        else:
            require(kind == 4 and p+4+field == sec[".plt"][0]+16, "wrong lookup call")
        changes.append(p)
    if name == "mixed":
        for p in changes:
            bad = bytearray(image)
            bad[p] ^= 1
            Path("damaged").write_bytes(bad)
            run(ref, "--check", "damaged", *args, failure="uncaught exception")


def rejected(ref, obj):
    buf = obj.read_bytes()
    sec = sections(buf)
    rows = list(rela_entries(buf, sec, ".rela.text"))
    lead, off, _, idx, _ = next(r for r in rows if r[2] == 20)
    call = lead + 24
    a, b = [r for r in rows if r[2] == 21][:2]
    text = sec[".text"][0]+off
    for p, fmt, value, reason in [
        (text-1, "B", 0, "invalid local-dynamic instruction"),
        (text+4, "B", 0x90, "invalid local-dynamic instruction"),
        (lead+16, "q", 0, "unpaired TLSLD"),
        (call, "Q", off+4, "unpaired TLSLD"),
        (call+12, "I", idx, "unpaired TLSLD"),
        (call+16, "q", -8, "unpaired TLSLD"),
        (sec[".symtab"][0]+24*idx+4, "B", 1, "non-TLS symbol in TLS section"),
        (b[0], "Q", a[1], "overlapping local-dynamic fields"),
        (a[0]+16, "q", -4096, "local TLS addend outside"),
        (a[0]+16, "q", 4096, "local TLS addend outside"),
    ]:
        bad = bytearray(buf)
        struct.pack_into("<"+fmt, bad, p, value)
        Path("bad.o").write_bytes(bad)
        run(ref, "-o", "invalid", "-shared", "-soname", "bad.so", "bad.o", failure=reason)
        require(not Path("invalid").exists(), "published malformed local TLS library")


def compare(ref, tools, cc):
    modules = [("mixed", 19, 40, 0), ("zero", 0, 0, 0), ("data", 19, 41, 5)]
    for name, first, value, count in modules:
        run(cc, "-O2", "-fPIC", "-ftls-model=local-dynamic", "-fasynchronous-unwind-tables",
            f"-DFIRST={first}", f"-DVALUE={value}", f"-DCOUNT={count}",
            "-x", "c", "-c", "-o", name+".o", "-", source=SOURCE)
    rejected(ref, Path("mixed.o"))
    for tool in tools:
        paths = []
        for name, *_ in modules:
            obj = Path(name+".o")
            path = Path(f"{name}-{Path(tool).name}.so")
            args = ["-shared", "-soname", path, obj]
            if name == "data":
                args = ["-z", "now", "-rpath", "$ORIGIN", *args]
            compare_library(ref, tool, path, args)
            if tool == ref:
                run(ref, "--check", path, *args)
                inspect(ref, path, obj, args, name)
                if name == "data":
                    run(ref, "--check", path, *args[2:], failure="invalid local TLS publication")
            paths.append(path.resolve())
        for mode in [[], ["LD_BIND_NOW=1"]]:
            run("env", *mode, sys.executable, "-c", PROBE, *paths)


def signed_offset(ref, tools):
    source = """
.section .tdata,"awT",@progbits
.long 42
.type tail,@tls_object
tail: .long 17
.size tail,4
.text
.globl before_tail
.type before_tail,@function
before_tail:
    .cfi_startproc
    sub $8,%rsp
    .cfi_adjust_cfa_offset 8
    lea tail@tlsld(%rip),%rdi
    call __tls_get_addr@PLT
    mov tail@dtpoff-4(%rax),%eax
    add $8,%rsp
    .cfi_adjust_cfa_offset -8
    ret
    .cfi_endproc
"""
    for framed in [False, True]:
        name = "framed" if framed else "signed"
        code = source if framed else "\n".join(s for s in source.splitlines() if ".cfi_" not in s)
        obj = assemble(name, code)
        for tool in tools:
            path = Path(f"{name}-{Path(tool).name}.so")
            args = ["-shared", "-soname", path, obj]
            compare_library(ref, tool, path, args, framed=framed)
            if tool == ref:
                run(ref, "--check", path, *args)
            value = run(sys.executable, "-c",
                        "import ctypes, sys; print(ctypes.CDLL(sys.argv[1]).before_tail())", path.resolve())
            require(value == "42\n", "signed DTPOFF32 addend did not reach the previous word")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--clang", default=shutil.which("clang-22") or "clang")
    args = parser.parse_args()
    ref = args.ref.resolve()
    tools = [ref, "ld.bfd"] + ([args.bald.resolve()] if args.bald else [])
    with tempfile.TemporaryDirectory() as root, chdir(root):
        signed_offset(ref, tools)
    for cc in ["gcc", args.clang]:
        with tempfile.TemporaryDirectory() as root, chdir(root):
            compare(ref, tools, cc)
    print("Lean local-dynamic TLS passed GCC, Clang, module, thread and mutation checks")


if __name__ == "__main__":
    main()
