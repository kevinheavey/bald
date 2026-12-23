"""Pack regular objects, retain interposable definitions and reuse imports across files."""

import argparse
from contextlib import chdir
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile

from link_dynamic import damaged, sections
from link_reference_tools import assemble, check_link, require, run


DEFS = """
__attribute__((aligned(128))) long cell = 17;
__attribute__((aligned(32))) int inc(int n) { return n+1; }
int twice(int n) { return n*2; }
"""

USES = """
extern long cell;
extern int inc(int), twice(int);
long *ptr = &cell;
int answer(void) { return twice(inc(20)); }
"""

CHECK = """
import ctypes as c
import sys
lib = c.CDLL(sys.argv[1])
ptr = c.POINTER(c.c_long).in_dll(lib, "ptr")
val = c.c_long.in_dll(lib, "cell")
assert c.addressof(val) % 128 == 0
assert c.cast(lib.inc, c.c_void_p).value % 32 == 0
assert c.addressof(ptr.contents) == c.addressof(val)
assert ptr[0] == 17
val.value = 45
assert ptr[0] == 45
print(lib.answer())
"""

START = """
.text
.globl _start
_start:
  call left@PLT
  mov %eax, %ebx
  call right@PLT
  lea (%rax,%rbx), %edi
  mov $60,%eax
  syscall
"""


def compile_c(cc, obj, code):
    run(cc, "-O2", "-fPIC", "-ffunction-sections", "-fdata-sections", "-x", "c", "-c", "-o", obj,
        "-", source=code)


def link(ref, out, args):
    run(ref, "-o", out, *args)
    check_link(ref, out, *args)


def library(ref, tools, cc):
    compile_c(cc, "uses.o", USES)
    compile_c(cc, "defs.o", DEFS)
    compile_c(cc, "override.o", "int inc(int n){return n+5;}")
    link(ref, "override.so", ["-shared", "-soname", "override.so", "override.o"])
    for order in [["uses.o", "defs.o"], ["defs.o", "uses.o"]]:
        args = ["-shared", "-soname", "libpair.so", *order]
        for tag, tool in tools:
            path = Path(f"{order[0]}-{tag}.so").resolve()
            run(tool, "-o", path, *args)
            if tool == ref:
                run(ref, "--check", path, *args)
                data = path.read_bytes()
                rels = run("readelf", "-Wr", path)
                require(sum("JUMP_SLOT" in row for row in rels.splitlines()) == 2, rels)
                require("R_X86_64_64" in rels and "cell" in rels, rels)
                table, _ = sections(data)[".eh_frame_hdr"]
                require(int.from_bytes(data[table+8:table+12], "little") == 3, "lost an input frame")
                for label in [".data", ".text", ".eh_frame_hdr", ".rela.plt", ".rela.dyn"]:
                    damaged(ref, path, args, label, 0, "uncaught exception")
            for flags in [[], ["LD_BIND_NOW=1"], ["LD_BIND_NOT=1"]]:
                for preload, expected in [([], 42), (["LD_PRELOAD=" + str(Path("override.so").resolve())], 50)]:
                    actual = run("env", "-i", *flags, *preload, sys.executable, "-c", CHECK, path)
                    require(actual == f"{expected}\n", (path, flags, preload, actual))


def versions(ref, tools, cc):
    compile_c(cc, "versioned.o", """
        int up(int n){return n+5;}
        int down(int n){return n-4;}
        __asm__(".symver up,op@@CURRENT,remove");
        __asm__(".symver down,op@PREVIOUS,remove");
    """)
    compile_c(cc, "apply.o", """
        extern int old(int), op(int);
        __asm__(".symver old,op@PREVIOUS");
        int apply(int n) { return op(old(n)); }
    """)
    Path("versions").write_text("PREVIOUS {}; CURRENT {};\n")
    opts = ["-shared", "-soname", "apply.so", "apply.o", "versioned.o"]
    for name, tool in tools:
        path = Path(f"apply-{name}.so").resolve()
        script = [] if tool == ref else ["--version-script=versions"]
        run(tool, "-o", path, *script, *opts)
        if tool == ref:
            run(ref, "--check", path, *opts)
            rels = run("readelf", "-Wr", path)
            require("op@PREVIOUS" in rels and "op@@CURRENT" in rels, rels)
        code = "import ctypes as c, sys; print(c.CDLL(sys.argv[1]).apply(41))"
        require(run(sys.executable, "-c", code, path) == "42\n", path)


def zeroes(ref, tools, cc):
    compile_c(cc, "arena.o", """
        __attribute__((aligned(4096))) unsigned char arena[16777217];
        unsigned char *limit = arena+16777216;
        extern long visits;
        int update(void) { return (int) ++visits + ++arena[16777216]; }
    """)
    compile_c(cc, "count.o", """
        __attribute__((aligned(128))) long visits;
        extern int update(void);
        int advance(void) { return update(); }
    """)
    check = """
import ctypes as c
import sys
lib = c.CDLL(sys.argv[1])
arena = (c.c_ubyte * 16777217).in_dll(lib, "arena")
count = c.c_long.in_dll(lib, "visits")
end = c.POINTER(c.c_ubyte).in_dll(lib, "limit")
assert c.addressof(arena) % 4096 == c.addressof(count) % 128 == 0
assert c.addressof(end.contents) == c.addressof(arena)+16777216
assert count.value == arena[0] == arena[4095] == arena[4096] == arena[-1] == 0
assert lib.advance() == 2
end[0] = 39
print(lib.advance(), count.value, arena[-1])
"""
    for first, last in [("arena.o", "count.o"), ("count.o", "arena.o")]:
        args = ["-shared", "-soname", "zero.so", first, last]
        for name, tool in tools:
            out = Path(f"{name}-{first}.so").resolve()
            run(tool, "-o", out, *args)
            require(out.stat().st_size < 65536, (out, out.stat().st_size))
            require(run(sys.executable, "-c", check, out) == "42 2 40\n", out)
            if tool != ref:
                continue
            run(ref, "--check", out, *args)
            data = out.read_bytes()
            table, = struct.unpack_from("<Q", data, 40)
            section = table+64*(1+list(sections(data)).index(".bss"))
            typ, flags, vaddr, _, size = struct.unpack_from("<IQQQQ", data, section+4)
            require((typ, flags, vaddr % 4096) == (8, 3, 0) and size >= 16777225, out)
            phnum, = struct.unpack_from("<H", data, 56)
            [rw] = [p for p in range(64, 64+56*phnum, 56)
                    if struct.unpack_from("<II", data, p) == (1, 6)]
            start, _, filesz, memsz = struct.unpack_from("<QQQQ", data, rw+16)
            require(start+filesz <= vaddr and start+memsz == vaddr+size, out)
            for offset in [section+4, section+32, rw+40, rw+4]:
                bad = bytearray(data)
                bad[offset] ^= 1
                Path("damaged").write_bytes(bad)
                run(ref, "--check", "damaged", *args, failure="uncaught exception")


def program(ref, tools, cc):
    compile_c(cc, "op.o", "int op(int x){return x+1;}")
    link(ref, "op.so", ["-shared", "-soname", "op.so", "--version", "OPS", "op.o"])
    compile_c(cc, "left.o", "extern int op(int); int left(void){return op(15);}")
    compile_c(cc, "right.o", "extern int op(int); int right(void){return op(25);}")
    assemble("start", START)
    args = ["-rpath", "$ORIGIN", "-pie", "--dynamic-linker", "/lib64/ld-linux-x86-64.so.2",
            "left.o", "start.o", "op.so", "right.o"]
    for tag, tool in tools:
        for mode in ["now", "lazy"]:
            path = Path(f"pie-{tag}-{mode}").resolve()
            flags = ["-z", mode, *args]
            run(tool, "-o", path, *flags)
            if tool == ref:
                run(ref, "--check", path, *flags)
                rels = run("readelf", "-Wr", path)
                require(rels.count("op@OPS") == 1, rels)
                tags = run("readelf", "-Wd", path)
                require(tags.count("(NEEDED)") == 1 and "[op.so]" in tags, tags)
            for env in [{}, {"LD_BIND_NOW": "1"}, {"LD_BIND_NOT": "1"}]:
                p = subprocess.run([path], env=env, capture_output=True, timeout=10)
                require((p.returncode, p.stdout, p.stderr) == (42, b"", b""), (path, env, p))
    run(ref, "-o", "bad", *args, "left.o", failure="multiple default definitions")
    run(ref, "-o", "bad", *args[:-1], failure="unresolved import")
    run(ref, "-o", "bad", *args[:-2], "right.o", "--runtime", "op.so", failure="unresolved import")
    run(ref, "--check", "pie-lean-lazy", *args[:5], "right.o", "start.o", "op.so", "left.o",
        failure="uncaught exception")
    require(not Path("bad").exists(), "published a failed link")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--clang", default=shutil.which("clang-22") or "clang")
    args = parser.parse_args()
    ref = args.reference.resolve()
    tools = [("lean", ref), ("gnu", "ld.bfd")]
    if args.bald:
        tools.append(("bald", args.bald.resolve()))
    for cc in ["gcc", args.clang]:
        with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
            library(ref, tools, cc)
            versions(ref, tools, cc)
            zeroes(ref, tools, cc)
            program(ref, tools, cc)
    print("Multi-object Lean DSOs and PIEs passed zero-fill, alignment, frame, interposition and binding checks")


if __name__ == "__main__":
    main()
