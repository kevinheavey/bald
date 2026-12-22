"""Exercise Lean's named IFUNC and local IRELATIVE writer with the real loader."""

import argparse
from contextlib import chdir
from pathlib import Path
import shutil
import struct
import sys
import tempfile

from link_dynamic import damaged, sections
from link_dynamic_code import build
from link_dynamic_objects import link
from link_dynamic_scope import execute
from link_dynamic_resolver_pages import protected_counter, protected_jump
from link_dynamic_resolvers import invalid_returns, resolver_rows, trace
from link_libc import INTERP
from link_reference_tools import assemble, at, rela_entries, require, run, symbol_name


LIB = "dispatch.so"
DSO = ["-shared", "-soname", LIB]
PIE = ["-rpath", "$ORIGIN", "-pie", "--dynamic-linker", INTERP]
PUBLIC = """
static int impl(void) { return 42; }
static int (*choose(void))(void) { return impl; }
int answer(void) __attribute__((ifunc("choose")));
"""
USE = """
int (*ptr)(void) = answer;
int (*get(void))(void) { return answer; }
int call(void) { return answer(); }
static int token;
int *local = &token;
int units = 7;
"""
OBSERVE = """
import ctypes as c, sys
lib = c.CDLL(sys.argv[1])
lib.get.restype = c.c_void_p
ptr = c.c_void_p.in_dll(lib, 'ptr').value
if sys.argv[3] == 'canonical':
    assert ptr == lib.get()
assert c.CFUNCTYPE(c.c_int)(lib.get())() == lib.call()
assert c.CFUNCTYPE(c.c_int)(ptr)() == lib.call()
if sys.argv[2] == 'public':
    assert ptr == c.cast(lib.answer, c.c_void_p).value
else:
    assert not hasattr(lib, 'answer')
print(lib.call())
"""
CLIENT = """
extern int answer(void);
extern int units;
int (*saved)(void) = answer;
int main(void) {
    if (saved != answer || saved() != answer()) return 1;
    return answer() + units - 7;
}
"""
START = """
.text
.globl _start
_start:
    call answer@PLT
    mov %eax,%edi
    mov $60,%eax
    syscall
"""


def compile_c(obj, source, *flags, cc="gcc"):
    run(cc, "-O2", "-ffunction-sections", "-fdata-sections", *flags,
        "-x", "c", "-c", "-o", obj, "-", source=source)


def observe(lib, public, expected=42, preload=None, canonical=True):
    env = ["env"]
    if preload:
        env += ["LD_PRELOAD="+str(preload.resolve())]
    value = run(*env, sys.executable, "-c", OBSERVE, lib.resolve(), "public" if public else "local",
                "canonical" if canonical else "stub")
    require(value.strip() == str(expected), (lib, value))


def dynsym(data, name):
    table = sections(data)
    start, size = table[".dynsym"]
    return [start+24*i for i in range(size//24) if symbol_name(data, table, i, True) == name]


def cross(ref, tools):
    Path("v.map").write_text("CHOOSE_1 { global: answer; call; ptr; get; units; };")
    for name, tool in tools:
        d = Path(name)
        d.mkdir()
        lib = d/LIB
        args = [*DSO, "--version-script=v.map", "public.o"]
        build(tool, ref, lib, args)
        observe(lib, True)
        data = lib.read_bytes()
        row, = dynsym(data, b"answer")
        require(data[row+4] == 0x1a, "IFUNC definition lost")
        if tool == ref:
            require(data[7] == 3, "expected ELFOSABI_GNU")
            for delta in [4, 8, 16]:
                damaged(ref, lib, args, ".dynsym", row-sections(data)[".dynsym"][0]+delta,
                        "uncaught exception")
            bad = bytearray(data)
            struct.pack_into("<Q", bad, row+8, sections(data)[".data"][0])
            Path("bad.so").write_bytes(bad)
            run(ref, "-o", "invalid", *PIE, "start.o", "bad.so", failure="invalid indirect provider")
        for client, linker in tools:
            out = d/("app-"+client)
            build(linker, ref, out, [*PIE, "start.o", "--as-needed", lib])
            execute(out)
            execute(out, 71, {"LD_PRELOAD": str(Path("override.so").resolve())})
        for mode in ["lazy", "now"]:
            out = d/mode
            args = ["-z", mode, "-z", "relro", *PIE, "--glibc", "client.o", lib]
            link(ref, out, args)
            execute(out)
            execute(out, 71, {"LD_PRELOAD": str(Path("override.so").resolve())})
            rows = trace(ref, out, args)
            require(rows and all(pc >= 1 << 32 and v == word for _, _, pc, v, word in rows), rows)
            dump = run("readelf", "-rW", out)
            for kind in ["R_X86_64_COPY", "R_X86_64_GLOB_DAT", "R_X86_64_64", "CHOOSE_1"]:
                require(kind in dump, (out, kind, dump))
        app = d/"resolver-app"
        opts = [*PIE, "start.o", lib]
        link(ref, app, opts)
        rows = trace(ref, app, opts)
        require(rows[-1][0] == "lazy" and rows[-1][3] == rows[-1][4], rows)
        # BFD can leave an R_NONE row in .rela.dyn alongside an IRELATIVE in .rela.plt.
        local = d/"private.so"
        build(tool, ref, local, ["-shared", "-soname", local.name, "local.o"])
        # BFD can return its IPLT entry for LEA while storing the selected address in data.
        observe(local, False, canonical=name != "bfd")
        opts = [*PIE, "--glibc", "invoke.o", local]
        link(ref, d/"local-app", opts)
        require(trace(ref, d/"local-app", opts), "missing provider IRELATIVE")
        execute(d/"local-app")


def prepared(ref):
    assemble("start", START)
    compile_c("client.o", CLIENT, "-fPIE", "-fno-plt")
    compile_c("invoke.o", "extern int call(void); int main(void){return call();}", "-fPIE")
    compile_c("public.o", PUBLIC+USE, "-fPIC")
    compile_c("bare.o", PUBLIC, "-fPIC", "-fno-asynchronous-unwind-tables")
    local = PUBLIC.replace("int answer", "static int answer")+USE
    compile_c("local.o", local, "-fPIC")
    compile_c("got.o", local, "-fPIC", "-fno-plt")
    compile_c("override.o", "int answer(void){return 71;}", "-fPIC")
    link(ref, "override.so", ["-shared", "-soname", "override.so", "override.o"])
    link(ref, "bare.so", ["-shared", "-soname", "bare.so", "bare.o"])
    value = run(sys.executable, "-c", "import ctypes; print(ctypes.CDLL('./bare.so').answer())")
    require(value.strip() == "42", "bare IFUNC dlsym")


def resolver_inputs(ref, clang):
    # The resolver needs flag's GLOB_DAT before the loader can fill ptr.
    # GCC and Clang reverse the two GOT entries in this fixture.
    source = """
    int flag = 1;
    static int a(void) { return 42; }
    static int b(void) { return 43; }
    static int (*choose(void))(void) { return flag ? a : b; }
    int answer(void) __attribute__((ifunc("choose")));
    """ + USE
    compile_c("preload.o", "int flag;", "-fPIC")
    preload = Path("flag.so")
    link(ref, preload, ["-shared", "-soname", preload.name, "preload.o"])
    for tag, cc in [("gcc", "gcc"), ("clang", clang)]:
        obj = tag+".o"
        compile_c(obj, source, "-fPIC", cc=cc)
        for mode in ["now", "lazy"]:
            lib = Path(f"{tag}-{mode}.so")
            args = ["-z", mode, *DSO, obj]
            link(ref, lib, args)
            rows = trace(ref, lib, args)
            require(len(rows) >= 2 and len({r[3] for r in rows}) == 1, rows)
            observe(lib, True)
            observe(lib, True, 43, preload)
            data = lib.read_bytes()
            table = sections(data)
            names = [symbol_name(data, table, i, True)
                     for _, _, _, i, _ in rela_entries(data, table, ".rela.dyn")]
            require(names.index(b"flag") < names.index(b"answer"), names)


def local_checks(ref):
    previous = Path("bare.so")
    for name, obj, options, public in [
        ("hidden", "local.o", [], False),
        ("got", "got.o", ["-z", "now"], False),
        ("bound", "public.o", ["-Bsymbolic-functions"], True),
        ("all", "public.o", ["-Bsymbolic"], True),
    ]:
        out = Path(name+".so")
        args = [*options, "-z", "relro", "-z", "pack-relative-relocs", *DSO, obj]
        link(ref, out, args)
        observe(out, public)
        observe(out, public, 42, Path("override.so"))
        data = out.read_bytes()
        table = sections(data)
        require(".relr.dyn" in table, "no packed relative pointers")
        rows = list(rela_entries(data, table, ".rela.dyn"))
        deferred = [row for row in rows if row[2] == 37]
        require(len(deferred) == 2 and rows[-2:] == deferred, rows)
        got, pointer = deferred
        rows = trace(ref, out, args)
        require([(k, s, pc) for k, s, pc, _, _ in rows] ==
                [("eager", a, r) for _, a, _, _, r in deferred], rows)
        require(rows[0][3] == rows[1][3] and all(v == w for _, _, _, v, w in rows), rows)
        trace(ref, out, args, fuel=1, failure="incomplete eager resolver execution")
        require(got[3] == pointer[3] == 0 and got[4] == pointer[4], "resolver mismatch")
        require(at(data, got[1]) == table[".got"][0], got)
        require(pointer[1] == symbol_address(data, b"ptr"), pointer)
        for pos, site, _, _, resolver in deferred:
            for delta in (0, 8, 12, 16):
                damaged(ref, out, args, ".rela.dyn", pos-table[".rela.dyn"][0]+delta,
                        "uncaught exception")
            damaged(ref, out, args, ".text", at(data, resolver)-table[".text"][0], "uncaught exception")
        if name == "hidden":
            start, n = table[".text"]
            require(data[start+n-6:start+n-4] == b"\xff\x25", "missing indirect tail jump")
            for delta in (n-6, n-4):
                damaged(ref, out, args, ".text", delta, "uncaught exception")
        repaired = Path(name+"-repair.so")
        run(ref, "--repair", previous, "-o", repaired, *args)
        require(repaired.read_bytes() == data, "IFUNC repair differs")
        previous = out

    # An executable binds its own definition through IRELATIVE even
    # when the regular request and resolver are in different files.
    link(ref, "own", [*PIE, "--glibc", "invoke.o", "public.o"])
    execute(Path("own"), 42, {"LD_PRELOAD": str(Path("override.so").resolve())})

    assemble("invalid", ".data\n.globl answer\n.type answer,@gnu_indirect_function\nanswer: .quad 0")
    run(ref, "-o", "invalid", *DSO, "invalid.o", failure="invalid GNU IFUNC resolver")
    assemble("addend", ".data\n.hidden answer\n.globl slot\nslot: .quad answer+1")
    run(ref, "-o", "invalid", *DSO, "bare.o", "addend.o", failure="invalid IFUNC pointer")


def symbol_address(data, name):
    row, = dynsym(data, name)
    value, = struct.unpack_from("<Q", data, row+8)
    return value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--clang", default=shutil.which("clang-22") or "clang")
    args = parser.parse_args()
    ref = args.reference.resolve()
    tools = [("lean", ref), ("bfd", "ld.bfd"), ("lld", "ld.lld")]
    if args.bald:
        tools.append(("bald", args.bald.resolve()))
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        prepared(ref)
        cross(ref, tools)
        resolver_inputs(ref, args.clang)
        local_checks(ref)
        resolver_rows(ref, tools)
        invalid_returns(ref)
        protected_counter(ref)
        protected_jump(ref)
    print("Lean checked public and local IFUNCs, IRELATIVE, interposition, COPY, RELR, repairs, resolver histories and RELRO pages")


if __name__ == "__main__":
    main()
