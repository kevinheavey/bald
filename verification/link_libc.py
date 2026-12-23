"""Exercise glibc process entry, pthreads and x86-64 local-exec TLS."""

import argparse
from contextlib import chdir
import os
from pathlib import Path
import struct
import subprocess
import tempfile

from link_dynamic import sections
from link_reference_tools import (
    assemble, at, compare_file, compare_linked, hosted, refuse_flips, refuse_linked, rela_entries, require, run, symbol_name,
)
from link_reference_tls import tls_header


INTERP = "/lib64/ld-linux-x86-64.so.2"

PROGRAM = """
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
static __thread volatile int init = 37;
static __thread volatile int count __attribute__((aligned(32)));

static void *worker(void *value) {
    if (init != 37 || count != 0) return 0;
    init++;
    count++;
    return value;
}

int main(int argc, char **argv, char **envp) {
    if (argc != 2 || argv[1][0] != 'q' || argv[2] || !envp || !envp[0]) return 1;
    const char *flag = getenv("PIE_TEST");
    if (!flag || *flag != 'x') return 2;
    if (init != 37 || count != 0) return 3;
    count = 77;
    init = 42;
    pthread_t thread;
    void *out;
    if (pthread_create(&thread, 0, worker, &out) ||
        pthread_join(thread, &out) || out != &out) return 4;
    if (count != 77) return 5;
    puts("tls ok");
    return init;
}
"""


# Check the return PCs on both sides of a frame with no frame pointer.
# The host supplies no manually registered unwind tables.
TRACE = """
#include <execinfo.h>

static __attribute__((noinline)) int sample(void *parent) {
    void *pcs[16];
    int n = backtrace(pcs, 16);
    return n >= 4 && pcs[1] == __builtin_return_address(0) && pcs[2] == parent;
}

static __attribute__((noinline)) int wrapper(int n) {
    return sample(__builtin_return_address(0)) ? n : 3;
}

int main(int argc, char **argv) {
    return wrapper(argc + 41) - 1;
}
"""


def exercise(path, stdout):
    for mode in [None, "LD_BIND_NOW", "LD_BIND_NOT"]:
        env = dict(os.environ, PIE_TEST="x")
        for key in ["LD_BIND_NOW", "LD_BIND_NOT"]:
            env.pop(key, None)
        if mode:
            env[mode] = "1"
        p = subprocess.run([path.resolve(), "q"], capture_output=True, timeout=10, env=env)
        require((p.returncode, p.stdout, p.stderr) == (42, stdout, b""), (path, mode, p))


def inspect(ref, path, args):
    data = path.read_bytes()
    sec = sections(data)
    require(data[16:18] == b"\x03\0", "expected ET_DYN")
    require("__libc_start_main@GLIBC_2.34" in run("readelf", "-Wr", path), "startup version")
    ph, template, size, length, align = tls_header(data)
    require((size, length, align) == (4, 36, 32), "unexpected TLS extent")
    require(data[template:template+4] == struct.pack("<I", 37), "wrong initializer")
    pc, = struct.unpack_from("<Q", data, 24)
    main = int(next(row for row in run("nm", path).splitlines() if row.endswith(" main")).split()[0], 16)
    refuse_flips(ref, path, args, [
        24, at(data, pc)+4, at(data, main), template, ph+33, ph+41, ph+48,
        sec[".got.plt"][0]+24, sec[".rela.plt"][0]+12, sec[".gnu.version"][0]+2,
        sec[".eh_frame"][0]+32, sec[".eh_frame_hdr"][0]+16,
        *(sec[name][0] for name in [".interp", ".plt", ".gnu.version_r", ".rela.plt", ".dynamic"])])


def compare_startup(ref, image, obj, mutate=False):
    compare_linked(ref, image)
    if not mutate:
        return
    data = image.read_bytes()
    sec = sections(data)
    pc, = struct.unpack_from("<Q", data, 24)
    start = at(data, pc)
    if data[start:start+4] == bytes.fromhex("f30f1efa"):
        start += 4
    [index] = [i for i in range(1, sec[".dynsym"][1]//24)
               if symbol_name(data, sec, i, True) == b"__libc_start_main"]
    [row] = [r for name in [".rela.dyn", ".rela.plt"] if name in sec
             for r in rela_entries(data, sec, name) if r[3] == index]
    # Entry, prologue, main, libc call, loader path, resolver slot and version.
    for offset in (24, start+6, start+23, start+30, sec[".interp"][0]+2,
                   row[0], sec[".gnu.version"][0]+2*index):
        damaged = bytearray(data)
        damaged[offset] ^= 1
        Path("bad-entry").write_bytes(damaged)
        refuse_linked(ref, "bad-entry")


def link(ref, bald, name, source, flags=(), stdout=b""):
    obj = name+".o"
    run("gcc", "-O2", "-fPIE", "-fasynchronous-unwind-tables",
        *flags, "-c", "-x", "c", "-", "-o", obj, source=source)
    out = Path(name)
    args = hosted(obj)
    run(ref, "-o", out, *args)
    compare_file(ref, out, *args)
    run(ref, "-o", name+".repeat", *args)
    require(out.read_bytes() == Path(name+".repeat").read_bytes(), "unstable startup")
    exercise(out, stdout)
    eager = Path(name+".now")
    run(ref, "-o", eager, *args, "-z", "now")
    compare_file(ref, eager, *args, "-z", "now")
    exercise(eager, stdout)
    compare_startup(ref, out, obj, name == "threads")
    for linker, extra in [("gnu", ["-fuse-ld=bfd"])] + ([("bald", ["-B./bin/"])] if bald else []):
        other = Path(name+"-"+linker)
        run("gcc", *extra, "-pie", "-o", other, obj, "-pthread")
        exercise(other, stdout)
        compare_startup(ref, other, obj, name == "threads")
    return out, args


def local_fields(ref, bald):
    # Use signed addends on either side of a symbol. The wide field
    # lives in text and is read by RIP-relative load before using FS.
    obj = assemble("offsets", """
.section .tdata,"awT",@progbits
.p2align 2
.long 37
.type item,@tls_object
item: .long 63,5
.size item,8
.section .tbss,"awT",@nobits
.p2align 6
.type tail,@tls_object
tail: .zero 4
.size tail,4
.text
.globl main
.type main,@function
main:
    mov prev(%rip),%rcx
    mov %fs:(%rcx),%eax
    add %fs:item@tpoff+4,%eax
    add %fs:tail@tpoff,%eax
    ret
.p2align 3
prev: .quad item@tpoff-4
""")
    path = Path("offsets")
    args = hosted(obj)
    run(ref, "-o", path, *args)
    compare_file(ref, path, *args)
    exercise(path, b"")
    data = path.read_bytes()
    _, _, size, length, align = tls_header(data)
    require((size, length, align) == (12, 68, 64), "wrong mixed template")
    delta = (length+align-1)//align*align
    main = at(data, int(next(row for row in run("nm", path).splitlines() if row.endswith(" main")).split()[0], 16))
    flips = []
    src = Path(obj).read_bytes()
    sec = sections(src)
    expected = {(b"item", 4): (23, 8), (b"tail", 0): (23, 64), (b"item", -4): (18, 0)}
    for _, off, kind, idx, addend in rela_entries(src, sec, ".rela.text"):
        code, offset = expected.pop((symbol_name(src, sec, idx, False), addend))
        fmt = "<q" if code == 18 else "<i"
        word, = struct.unpack_from(fmt, data, main+off)
        require(code == kind and delta+word == offset, "wrong thread-relative field")
        flips.append(main+off+struct.calcsize(fmt)-1)
    require(not expected, "missing local-exec offset")
    refuse_flips(ref, path, args, flips)
    for name, extra in [("gnu", ["-fuse-ld=bfd"])] + ([("bald", ["-B./bin/"])] if bald else []):
        other = Path("offsets-"+name)
        run("gcc", *extra, "-pie", "-o", other, obj)
        exercise(other, b"")


def invalid(ref):
    main = ".globl main\n.type main,@function\nmain: "
    for code, reason in [
        (".globl other\nother: ret", "undefined reference to `main'"),
        (main+"call unknown; ret", "undefined reference to `unknown'"),
        (main+"movabs $main,%rax; ret", "needs a run-time relocation in read-only storage"),
        (main+".byte 0xe8\nhere: .long 0\n"
         ".reloc here, R_X86_64_PLT32, puts-4\n.reloc here, R_X86_64_PC32, main-4", "fails its relocation check"),
        (main+"mov %fs:x@tpoff,%eax; ret\n"
         ".section .tbss,\"awT\",@nobits\n.type x,@tls_object\nx: .zero 0x80000010", "against x is out of range"),
    ]:
        run(ref, "-o", "bad", *hosted(assemble("invalid", code)), failure=reason)
        require(not Path("bad").exists(), "published rejected input")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    args = parser.parse_args()
    ref = args.ref.resolve()
    bald = args.bald.resolve() if args.bald else None
    with tempfile.TemporaryDirectory() as directory, chdir(directory):
        if bald:
            Path("bin").mkdir()
            Path("bin/ld").symlink_to(bald)
        link(ref, bald, "simple", "int main(int argc, char **argv) { return 40+argc; }",
             ["-fno-asynchronous-unwind-tables", "-fno-unwind-tables"])
        link(ref, bald, "trace", TRACE, ["-ffunction-sections", "-fomit-frame-pointer",
                                         "-fno-optimize-sibling-calls"])
        broken = bytearray(Path("trace.o").read_bytes())
        broken[sections(broken)[".eh_frame"][0]] ^= 1
        Path("broken.o").write_bytes(broken)
        run(ref, "-o", "bad", *hosted("broken.o"), failure="link-reference: ")
        link(ref, bald, "init", "static __thread volatile int x=37; int main(void){ return x+5; }")
        link(ref, bald, "zero", "static __thread volatile int x __attribute__((aligned(64)));"
             "int main(void){ return x+42; }")
        exe, args = link(ref, bald, "threads", PROGRAM, ["-ffunction-sections", "-fdata-sections"], b"tls ok\n")
        inspect(ref, exe, args)
        local_fields(ref, bald)
        invalid(ref)
    print("Lean glibc startup, pthread TLS, backtraces, binding modes and mutation checks passed")


if __name__ == "__main__":
    main()
