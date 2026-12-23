"""Load the Lean reference linker's ELF output in a fresh glibc process."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from link_reference_tools import assemble, check_link, compare_file, require, run


def sections(image):
    start, = struct.unpack_from("<Q", image, 40)
    count, strings = struct.unpack_from("<HH", image, 60)
    names, = struct.unpack_from("<Q", image, start + 64 * strings + 24)
    result = {}
    for i in range(1, count):
        p = start + i * 64
        name, = struct.unpack_from("<I", image, p)
        off, size = struct.unpack_from("<QQ", image, p + 24)
        result[image[names + name:].split(b"\0", 1)[0].decode()] = (off, size)
    return result


def frame_groups(data, ordinary, personalities):
    sec = sections(data)
    off, size = sec[".eh_frame"]
    header, length = sec[".eh_frame_hdr"]
    pos = off
    cies = []
    records = []
    while pos < off+size-4:
        n, back = struct.unpack_from("<II", data, pos)
        require(n >= 16 and n%4 == 0, "invalid frame extent")
        if back == 0:
            cies.append(pos)
        else:
            require(pos+4-back == cies[-1], "backlink to wrong CIE group")
            pc = pos+8+struct.unpack_from("<i", data, pos+8)[0]
            records.append((pc, pos))
        pos += 4+n
    require(pos == off+size-4 and length == 12+len(records)*8, "invalid frame count")
    keys = [(header+pc, header+fde) for pc, fde in
            struct.iter_unpack("<ii", data[header+12:header+length])]
    require(keys == sorted(records), "unsorted or incomplete unwind index")
    names = [data[p+9:p+14].split(b"\0", 1)[0] for p in cies]
    require(names == ([b"zR"] if ordinary else []) + [b"zPLR"]*personalities, names)
    return [p-off for p in cies[-personalities:]]


def frame_index(data, ordinary):
    return frame_groups(data, ordinary, 1)[0]


def damaged(ref, path, args, label, delta, reason, mode="--check"):
    image = bytearray(Path(path).read_bytes())
    off, size = sections(image)[label]
    require(0 <= delta < size, (label, delta, size))
    image[off + delta] ^= 1
    Path("damaged").write_bytes(image)
    if mode == "file":
        compare_file(ref, "damaged", *args, failure=reason)
    else:
        check_link(ref, "damaged", *args, failure=reason)


def observe(path, code, expected):
    result = run("env", f"LD_LIBRARY_PATH={Path.cwd()}", sys.executable, "-c", "import ctypes as c, sys\nlib=c.CDLL(sys.argv[1])\n" + code,
                 str(Path(path).resolve()))
    require(result == expected + "\n", (path, result, expected))


def exports(ref, bald):
    obj = assemble("one", """
.data
.p2align 6
.globl quantity
.type quantity,@object
quantity: .quad 123456789
.size quantity,.-quantity
""")
    args = ["-shared", "-soname", "one.so", obj]
    run(ref, "-o", "one.so", *args)
    run(ref, "--check", "one.so", *args)
    run(ref, "-o", "again.so", *args)
    require(Path("one.so").read_bytes() == Path("again.so").read_bytes(), "unstable dynamic link")
    observe("one.so", """x = c.c_long.in_dll(lib, 'quantity')
print(x.value, c.addressof(x) % 64)
x.value += 1
print(c.c_long.in_dll(lib, 'quantity').value)""", "123456789 0\n123456790")
    for section, delta, reason in [
        (".dynamic", 8, "empty library name"),
        (".dynsym", 40, "changed ELF field"),
        (".hash", 8, "incomplete dynamic hash"),
        (".gnu.hash", 28, "incomplete dynamic hash"),
        (".data", 1, "changed ELF field"),
    ]:
        damaged(ref, "one.so", args, section, delta, reason)

    run("gcc", "-c", "-x", "c", "-fPIC", "-fno-asynchronous-unwind-tables", "-o", "many.o", "-",
        source="long left = -4, right = 64; int answer(void) { return 71; }")
    tools = [(ref, "lean.so"), ("ld.bfd", "gnu.so")]
    if bald:
        tools.append((bald, "bald.so"))
    for tool, out in tools:
        run(tool, "-o", out, "-shared", "-soname", "many.so", "many.o")
        compare_file(ref, out, "-shared", "-soname", "many.so", "many.o")
        damaged(ref, out, ["-shared", "-soname", "many.so", "many.o"], ".data", 0,
                "changed contents", "file")
        observe(out, "print(c.c_long.in_dll(lib,'left').value, c.c_long.in_dll(lib,'right').value, lib.answer())",
                "-4 64 71")
    hidden = assemble("private", ".data\n.globl item\n.hidden item\nitem: .quad 1")
    run(ref, "-o", "private.so", "-shared", "-soname", "private.so", hidden)
    require("item" not in run("readelf", "--dyn-syms", "private.so"), "leaked a hidden symbol")
    observe("private.so", """try:
    c.c_long.in_dll(lib, 'item')
except ValueError:
    print('hidden')""", "hidden")
    invalid = bytearray(Path(hidden).read_bytes())
    symbols, size = sections(invalid)[".symtab"]
    invalid[symbols+size-24+5] = 4
    Path("other.o").write_bytes(invalid)
    run(ref, "-o", "bad.so", "-shared", "-soname", "bad.so", "other.o", failure="unsupported external symbol or visibility")
    bad = assemble("unsupported", '.section .unsupported,"aw",@nobits\n.globl zero\nzero: .skip 8')
    run(ref, "-o", "bad.so", "-shared", "-soname", "bad.so", bad, failure="expected ordinary")
    require(not Path("bad.so").exists(), "published failed link")


def dependencies(ref, bald):
    provider = assemble("provider", """
.data
.globl value, bias
.type value,@object
.type bias,@object
value: .quad 17, 91
.size value,.-value
bias: .quad 23
.size bias,.-bias
""")
    other = assemble("other", """
.data
.globl value, delta
.type value,@object
.type delta,@object
value: .quad 55, 68
delta: .quad 38
""")
    run("gcc", "-c", "-x", "c", "-fPIC", "-o", "refs.o", "-",
        source="""extern long value[], bias, delta;
        long *refs[] = {value, value+1, &bias, &delta, value-1};""")
    run(ref, "-o", "liba.so", "-shared", "-soname", "liba.so", "--version", "A_1", provider)
    run(ref, "-o", "libb.so", "-shared", "-soname", "libb.so", "--version", "B_1", other)
    read = """ptr = c.POINTER(c.c_long)
a = (ptr*5).in_dll(lib, 'refs')
print(a[0][0], a[1][0], a[2][0], a[3][0], a[4][1])"""
    lookup = """
dlvsym = c.CDLL(None).dlvsym
dlvsym.argtypes = (c.c_void_p, c.c_char_p, c.c_char_p)
dlvsym.restype = c.c_void_p
print(dlvsym(lib._handle, b'refs', b'API_1') == c.addressof(a),
      dlvsym(lib._handle, b'refs', b'API_2') is None)"""
    flags = ["-shared", "-soname", "librefs.so", "--version", "API_1", "refs.o"]
    libs = ["liba.so", "libb.so"]
    Path("api.map").write_text("API_1 { global: refs; };\n")
    for i, order in enumerate([libs, libs[::-1]]):
        out = f"refs{i}.so"
        run(ref, "-o", out, *flags, *order)
        run(ref, "--check", out, *flags, *order)
        expected = "17 91 23 38 17" if i == 0 else "55 68 23 38 55"
        observe(out, read + lookup, expected + "\nTrue True")
        for tool in ["ld.bfd"] + ([bald] if bald else []):
            run(tool, "-o", "external.so", "-shared", "-soname", "librefs.so", "--version-script=api.map",
                "refs.o", *order)
            script = ["-shared", "-soname", "librefs.so", "--version-script=api.map", "refs.o", *order]
            compare_file(ref, "external.so", *script)
            damaged(ref, "external.so", script, ".rela.dyn", 16, "refs.o:", "file")
            observe("external.so", read, expected)

    for label, delta, reason in [
        (".gnu.version_d", 36, "Verdef hash"),
        (".gnu.version_r", 16, "Vernaux hash"),
        (".gnu.version", 2, "unsupported dynamic symbol"),
        (".rela.dyn", 16, "dynamic publication"),
    ]:
        damaged(ref, "refs0.so", flags + libs, label, delta, reason)
    # These file bytes are overwritten by RELA at load time.
    damaged(ref, "refs0.so", flags + libs, ".data", 0, "changed ELF field")
    compare_file(ref, "damaged", "-shared", "-soname", "librefs.so", "--version-script=api.map", "refs.o", *libs)
    run(ref, "-o", "missing.so", "-z", "defs", *flags, "liba.so", failure="unresolved import")
    run(ref, "--check", "refs0.so", *flags, *libs[::-1], failure="dynamic publication")
    run(ref, "-o", "wrong.so", "-shared", "-soname", "liba.so", "--version", "A_2", provider)
    run(ref, "--check", "refs0.so", *flags, "wrong.so", "libb.so", failure="missing provider version")
    Path("exports.map").write_text("A_1 { global: value; bias; };\n")
    for i, tool in enumerate(["ld.bfd"] + ([bald] if bald else [])):
        run(tool, "-shared", "-soname", "external.so", "-o", "external.so", "--version-script=exports.map", provider)
        out = f"mixed{i}.so"
        run(ref, "-o", out, *flags, "external.so", "libb.so")
        observe(out, read, "17 91 23 38 17")


def binding_flags(path):
    data = Path(path).read_bytes()
    off, size = sections(data)[".dynamic"]
    tags = dict(struct.iter_unpack("<QQ", data[off:off+size]))
    return tags.get(30, 0), tags.get(0x6ffffffb, 0)


def execute(path, expected, trace=None):
    for mode in ({}, {"LD_BIND_NOW": "1"}, {"LD_BIND_NOT": "1"}):
        env = {"LD_LIBRARY_PATH": str(Path.cwd()), **mode}
        if trace:
            env["LD_DEBUG"] = "bindings"
        p = subprocess.run(["./" + path], capture_output=True, text=True, env=env, timeout=5)
        require(p.returncode == expected and not p.stdout, (path, mode, p))
        if trace:
            # Eager resolution binds even the unreachable call after exit.
            # LD_BIND_NOT repeats lookup only for lazy slots.
            bindings = [line for line in p.stderr.splitlines() if "binding file" in line and "libmath.so" in line]
            eager = trace == "now" or "LD_BIND_NOW" in mode
            repeat = not eager and "LD_BIND_NOT" in mode
            for name, count in [("inc", 2 if repeat else 1), ("twice", 1), ("unused", int(eager))]:
                hits = [line for line in bindings if f"{name}'" in line and "MATH_1" in line]
                require(len(hits) == count, (mode, name, bindings))
        else:
            require(not p.stderr, (path, mode, p.stderr))


def calls(ref, bald):
    flags = ["-pie", "--dynamic-linker", "/lib64/ld-linux-x86-64.so.2"]
    run("gcc", "-x", "c", "-c", "-fPIC", "-fno-asynchronous-unwind-tables", "-o", "math.o", "-",
        source="""int inc(int x) { return x+5; } int twice(int x) { return x*2; }
        int unused(void) { return -1; } long seed=8;""")
    run(ref, "-o", "libmath.so", "-shared", "-soname", "libmath.so", "--version", "MATH_1", "math.o")
    start = assemble("start", """
.text
nop
.globl _start
_start:
    mov $8,%edi
    call inc@PLT
    mov %eax,%edi
    call twice@PLT
    mov %eax,%edi
    call inc@PLT
    mov %eax,%edi
    mov $60,%eax
    syscall
    call unused@PLT
.data
.quad seed
""")
    args = flags + [start, "libmath.so"]
    run(ref, "-o", "app", *args)
    run(ref, "--check", "app", *args)
    table = sections(Path("app").read_bytes())
    require(table[".rela.plt"][1] == 72 and table[".rela.dyn"][1] == 24, table)
    execute("app", 31, trace="lazy")
    run(ref, "-o", "lazy", "-z", "lazy", *args)
    require(Path("app").read_bytes() == Path("lazy").read_bytes(), "expected lazy by default")
    run(ref, "-o", "eager", "-z", "now", *args)
    run(ref, "--check", "eager", "-z", "now", *args)
    run(ref, "--check", "app", "-z", "now", *args, failure="dynamic publication")
    run(ref, "--check", "eager", *args, failure="dynamic publication")
    compare_file(ref, "eager", "-z", "now", *args)
    compare_file(ref, "app", *args)
    for path, mode in [("eager", "lazy"), ("app", "now")]:
        compare_file(ref, path, "-z", mode, *args, failure="bound at a different time")
    require(binding_flags("app") == (0, 0x8000000), "wrong lazy PIE flags")
    require(binding_flags("eager") == (8, 0x8000001), "wrong eager PIE flags")
    execute("eager", 31, trace="now")
    for label, delta in [(".interp", 1), (".text", 7), (".plt", 2), (".plt", 23), (".got.plt", 24)]:
        damaged(ref, "app", args, label, delta, "changed ELF field")
    damaged(ref, "app", args, ".rela.plt", 12, "null symbol")
    for tool in ["ld.bfd"] + ([bald] if bald else []):
        run(tool, "-o", "external", *args)
        execute("external", 31)
        compare_file(ref, "external", *args)
        for label, delta, reason in [
            (".text", 1, "changed caller instructions"),
            (".plt", 2, "PLT resolver path differs"),
            (".plt", 23, "PLT resolver path differs"),
            (".got.plt", 24, "PLT resolver path differs"),
        ]:
            damaged(ref, "external", args, label, delta, reason, "file")
        for style in ["sysv", "gnu"]:
            run(tool, "-o", "now", "-z", "now", f"--hash-style={style}", *args)
            compare_file(ref, "now", "-z", "now", *args)
            execute("now", 31)

    # Change a call to point at a different, entirely valid PLT entry.
    # The resolver and version tables still agree with each other.
    image = bytearray(Path("app").read_bytes())
    text = table[".text"][0]
    disp, = struct.unpack_from("<i", image, text+14)
    struct.pack_into("<i", image, text+7, disp+7)
    Path("wrong-call").write_bytes(image)
    compare_file(ref, "wrong-call", *args, failure="reference to `inc' differs")

    # A compiler-generated caller loaded as a DSO exercises rebasing of
    # both its own PLT and the provider under dlopen.
    run("gcc", "-x", "c", "-c", "-fPIC", "-fno-asynchronous-unwind-tables", "-o", "wrap.o", "-",
        source="""extern int inc(int), twice(int);
        extern long seed;
        long *initial = &seed;
        int wrap(int x) { return twice(inc(x)); }""")
    wrapper = ["-shared", "-soname", "wrap.so", "wrap.o", "libmath.so"]
    run(ref, "-o", "wrap.so", *wrapper)
    run(ref, "-o", "now.so", "-z", "now", *wrapper)
    require(binding_flags("now.so") == (8, 1), "wrong eager shared object flags")
    compare_file(ref, "now.so", "-z", "now", *wrapper)
    observe("now.so", "print(lib.wrap(16))", "42")
    for tool in ["ld.bfd"] + ([bald] if bald else []):
        run(tool, "-o", "other-wrap.so", *wrapper)
        compare_file(ref, "other-wrap.so", *wrapper)
        compare_file(ref, "other-wrap.so", *wrapper)
        damaged(ref, "other-wrap.so", wrapper, ".text", 0, "changed caller instructions", "file")

    # The code bytes and resolver still match, but the caller could now
    # be written through the load segment.
    image = bytearray(Path("wrap.so").read_bytes())
    ph, = struct.unpack_from("<Q", image, 32)
    count, = struct.unpack_from("<H", image, 56)
    [rx] = [off for off in range(ph, ph+56*count, 56) if struct.unpack_from("<II", image, off) == (1, 5)]
    image[rx+4] |= 2
    Path("writable").write_bytes(image)
    compare_file(ref, "writable", *wrapper, failure="unmapped or writable code")
    observe("wrap.so", """initial = c.POINTER(c.c_long).in_dll(lib, 'initial')
print(initial[0], lib.wrap(10), lib.wrap(16), initial[0])""", "8 30 42 8")
    bad = assemble("invalid", ".text\n.globl _start\n_start: call seed@PLT")
    run(ref, "-o", "bad", *flags, bad, "libmath.so", failure="expected function import")
    run(ref, "-o", "bad", *flags, "math.o", failure="missing _start")
    bad = assemble("wrong", ".text\n.globl _start\n_start: call inc@PLT+1")
    run(ref, "-o", "bad", *flags, bad, "libmath.so", failure="expected PLT32")


def diamond(ref, bald):
    # The two direct dependencies both call the same versioned leaf.
    # Its snapshot is available to the loader, outside link-time selection.
    def library(name, source, *dependencies, soname=None):
        run("gcc", "-O2", "-x", "c", "-c", "-fPIC", "-fno-asynchronous-unwind-tables",
            "-o", name + ".o", "-", source=source)
        identity = soname or name
        path = f"lib{name}.so"
        run(ref, "-o", path, "-shared", "-soname", f"lib{identity}.so",
            "--version", identity.upper() + "_1", name + ".o", *dependencies)
        return path

    leaf = library("step", "int step(int x) { return x+5; }")
    route = library("route", "extern int step(int); int route(int x) { return step(step(x)); }", leaf)
    extra = library("extra", "extern int step(int); int extra(int x) { return 2*step(x); }", leaf)
    start = assemble("chain", """
.text
.globl _start
_start:
    mov $6,%edi
    call route@PLT
    mov %eax,%edi
    call extra@PLT
    mov %eax,%edi
    mov $60,%eax
    syscall
""")
    flags = ["-pie", "--dynamic-linker", "/lib64/ld-linux-x86-64.so.2"]
    direct = flags + [start, route, extra]
    args = direct + ["--runtime", leaf]
    run(ref, "-o", "chain", *args)
    run(ref, "--check", "chain", *args)
    needed = [line.split("[")[1].split("]")[0] for line in run("readelf", "-dW", "chain").splitlines()
              if "(NEEDED)" in line]
    require(needed == [route, extra], needed)
    execute("chain", 42)
    Path("route.map").write_text("ROUTE_1 { global: route; };\n")
    for tool in ["ld.bfd"] + ([bald] if bald else []):
        # At -O2 the second call in route can be a tail jump.
        run(tool, "-o", "alternate.so", "-shared", "-soname", route,
            "--version-script=route.map", "route.o", leaf)
        compare_file(ref, "alternate.so", "-shared", "-soname", route,
            "--version-script=route.map", "route.o", leaf)
        run(tool, "-o", "external-chain", "-rpath-link", ".", *direct)
        compare_file(ref, "external-chain", *direct)
        execute("external-chain", 42)

    run(ref, "-o", "incomplete", *direct, failure="dependency")
    run(ref, "--check", "chain", *args, leaf, failure="ambiguous dependency name")
    # The SONAME and version still match, but neither wrapper can bind step.
    stale = library("stale", "int other(int x) { return x; }", soname="step")
    run(ref, "--check", "chain", *direct, "--runtime", stale, failure="unresolved eager binding")
    wrong = assemble("indirect", ".text\n.globl _start\n_start: call step@PLT")
    run(ref, "-o", "bad", *flags, wrong, route, "--runtime", leaf, failure="unresolved import")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path)
    args = parser.parse_args()
    ref = args.reference.resolve()
    bald = args.bald.resolve() if args.bald else None
    with tempfile.TemporaryDirectory() as root, chdir(root):
        exports(ref, bald)
        dependencies(ref, bald)
        calls(ref, bald)
        diamond(ref, bald)
    print("Dynamic reference ELF exports, versioned imports, dlopen, PLT calls, dependency diamond and corruption checks passed")


if __name__ == "__main__":
    main()
