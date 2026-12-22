"""Exercise glibc process entry, pthreads and x86-64 local-exec TLS."""

import argparse
from contextlib import chdir
import os
from pathlib import Path
import struct
import subprocess
import tempfile

from link_dynamic import sections
from link_reference_tools import assemble, at, rela_entries, require, run, symbol_name
from link_reference_tls import tls_header


INTERP = "/lib64/ld-linux-x86-64.so.2"
ARGS = ["-pie", "--dynamic-linker", INTERP, "--glibc"]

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


def inspect(ref, path, obj):
    data = path.read_bytes()
    sec = sections(data)
    require(data[16:18] == b"\x03\0", "expected ET_DYN")
    pos, = struct.unpack_from("<Q", data, 24)
    off = at(data, pos)
    require(off == sec[".text"][0], "entry outside startup")
    main = pos+27+struct.unpack_from("<i", data, off+23)[0]
    start = pos+32+struct.unpack_from("<i", data, off+28)[0]
    dynsym, dynsize = sec[".dynsym"]
    require(main == struct.unpack_from("<Q", data, dynsym+dynsize-16)[0], "wrong main")
    require(at(data, start) == sec[".plt"][0]+16, "wrong startup PLT")
    require("__libc_start_main@GLIBC_2.34" in run("readelf", "-Wr", path), "startup version")
    ph, template, size, length, align = tls_header(data)
    require((size, length, align) == (4, 36, 32), "unexpected TLS extent")
    require(data[template:template+4] == struct.pack("<I", 37), "wrong initializer")
    changes = [24, off, off+23, off+27, off+28, off+32, at(data, main), template,
               ph+32, ph+40, ph+48, dynsym+24, dynsym+28, dynsym+dynsize-16,
               sec[".got.plt"][0]+24, sec[".rela.plt"][0]+12, sec[".gnu.version"][0]+2,
               sec[".eh_frame"][0]+32, sec[".eh_frame_hdr"][0]+16]
    for name in [".interp", ".plt", ".got.plt", ".dynstr", ".gnu.version",
                 ".gnu.version_r", ".rela.plt", ".dynamic"]:
        changes.append(sec[name][0])
    for p in changes:
        bad = bytearray(data)
        bad[p] ^= 1
        Path("damaged").write_bytes(bad)
        run(ref, "--check", "damaged", *ARGS, obj, failure="uncaught exception")


def compare_startup(ref, image, obj, mutate=False):
    run(ref, "--compare-startup", image, *ARGS, obj)
    if obj != "simple.o":
        run(ref, "--compare-unwind", image, *ARGS, obj)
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
        run(ref, "--compare-startup", "bad-entry", *ARGS, obj, failure="uncaught exception")


def link(ref, bald, name, source, flags=(), stdout=b""):
    obj = name+".o"
    run("gcc", "-O2", "-fPIE", "-fasynchronous-unwind-tables",
        *flags, "-c", "-x", "c", "-", "-o", obj, source=source)
    out = Path(name)
    run(ref, "-o", out, *ARGS, obj)
    run(ref, "--check", out, *ARGS, obj)
    run(ref, "-o", name+".repeat", *ARGS, obj)
    require(out.read_bytes() == Path(name+".repeat").read_bytes(), "unstable startup")
    exercise(out, stdout)
    eager = Path(name+".now")
    run(ref, "-o", eager, "-z", "now", *ARGS, obj)
    run(ref, "--check", eager, "-z", "now", *ARGS, obj)
    exercise(eager, stdout)
    compare_startup(ref, out, obj, name == "threads")
    for linker, extra in [("gnu", ["-fuse-ld=bfd"])] + ([("bald", ["-B./bin/"])] if bald else []):
        other = Path(name+"-"+linker)
        run("gcc", *extra, "-pie", "-o", other, obj, "-pthread")
        exercise(other, stdout)
        compare_startup(ref, other, obj, name == "threads")
    return out, obj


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
    run(ref, "-o", path, *ARGS, obj)
    run(ref, "--check", path, *ARGS, obj)
    exercise(path, b"")
    data = path.read_bytes()
    _, _, size, length, align = tls_header(data)
    require((size, length, align) == (12, 68, 64), "wrong mixed template")
    delta = (length+align-1)//align*align
    dynsym, n = sections(data)[".dynsym"]
    main = at(data, struct.unpack_from("<Q", data, dynsym+n-16)[0])
    src = Path(obj).read_bytes()
    sec = sections(src)
    expected = {(b"item", 4): (23, 8), (b"tail", 0): (23, 64), (b"item", -4): (18, 0)}
    for _, off, kind, idx, addend in rela_entries(src, sec, ".rela.text"):
        code, offset = expected.pop((symbol_name(src, sec, idx, False), addend))
        fmt = "<q" if code == 18 else "<i"
        word, = struct.unpack_from(fmt, data, main+off)
        require(code == kind and delta+word == offset, "wrong thread-relative field")
        bad = bytearray(data)
        bad[main+off+struct.calcsize(fmt)-1] ^= 1
        Path("damaged").write_bytes(bad)
        run(ref, "--check", "damaged", *ARGS, obj, failure="uncaught exception")
    require(not expected, "missing local-exec offset")
    for name, extra in [("gnu", ["-fuse-ld=bfd"])] + ([("bald", ["-B./bin/"])] if bald else []):
        other = Path("offsets-"+name)
        run("gcc", *extra, "-pie", "-o", other, obj)
        exercise(other, b"")


def invalid(ref):
    for code, reason in [
        (".globl other\nother: ret", "missing main"),
        (".globl main\nmain: ret", "invalid main"),
        (".globl main\n.type main,@function\nmain: call unknown; ret", "unresolved import"),
        (".globl main\n.type main,@function\nmain: movabs $main,%rax; ret", "invalid local PC32"),
        (".globl main\n.type main,@function\nmain: .long puts@plt; ret", "PLT32"),
        (".globl main\n.type main,@function\nmain: .byte 0xe8\nhere: .long 0\n"
         ".reloc here, R_X86_64_PLT32, puts-4\n.reloc here, R_X86_64_PC32, main-4", "overlapping"),
        (".globl main\n.type main,@function\nmain: mov %fs:x@tpoff,%eax; ret\n"
         ".section .tbss,\"awT\",@nobits\n.type x,@tls_object\nx: .zero 0x80000010",
         "executable TLS field"),
    ]:
        obj = assemble("invalid", code)
        run(ref, "-o", "bad", *ARGS, obj, failure=reason)
        require(not Path("bad").exists(), "published rejected input")
    run(ref, "-o", "bad", "-pie", "--dynamic-linker", "relative", "--glibc", "simple.o",
        failure="invalid interpreter")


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
        simple, _ = link(ref, bald, "simple", "int main(int argc, char **argv) { return 40+argc; }",
                         ["-fno-asynchronous-unwind-tables", "-fno-unwind-tables"])
        require(".eh_frame_hdr" not in sections(simple.read_bytes()), "unexpected empty index")
        exe, obj = link(ref, bald, "trace", TRACE, ["-ffunction-sections", "-fomit-frame-pointer",
                                                 "-fno-optimize-sibling-calls"])
        require(sections(exe.read_bytes())[".eh_frame_hdr"][1] == 12+8*3, "missing trace frame")
        broken = bytearray(Path(obj).read_bytes())
        broken[sections(broken)[".eh_frame"][0]+16] ^= 1
        Path("broken.o").write_bytes(broken)
        run(ref, "-o", "bad", *ARGS, "broken.o", failure="unwind record")
        link(ref, bald, "init", "static __thread volatile int x=37; int main(void){ return x+5; }")
        link(ref, bald, "zero", "static __thread volatile int x __attribute__((aligned(64)));"
             "int main(void){ return x+42; }")
        exe, obj = link(ref, bald, "threads", PROGRAM, ["-ffunction-sections", "-fdata-sections"], b"tls ok\n")
        inspect(ref, exe, obj)
        local_fields(ref, bald)
        invalid(ref)
    print("Lean glibc startup, pthread TLS, backtraces, binding modes and mutation checks passed")


if __name__ == "__main__":
    main()
