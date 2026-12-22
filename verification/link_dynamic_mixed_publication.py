"""Compare COPY transfers and executed IFUNC resolutions across independently linked groups."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import sys
import tempfile

from link_dynamic import sections
from link_dynamic_code import build
from link_dynamic_ifunc import PIE, PUBLIC, compile_c, dynsym
from link_dynamic_scope import execute
from link_reference_tools import assemble, at, rela_entries, require, run


BOTH = PUBLIC.replace("42", "37") + "int count = 5;"
ENTRY = """.text
.globl _start
.type _start,@function
_start:
    call answer@PLT
    mov count(%rip), %edi
    add %eax, %edi
    mov $60, %eax
    syscall
.size _start,.-_start
"""
DATA = """
struct item { struct item *self; int value; };
struct item record __attribute__((aligned(64))) = {&record,42};
"""
SELF = """.text
.globl _start
.type _start,@function
_start:
    lea record(%rip), %rcx
    mov $1, %edi
    cmp (%rcx), %rcx
    jne 1f
    mov 8(%rcx), %edi
1:  mov $60, %eax
    syscall
.size _start,.-_start
"""
SHARED = """
extern int answer(void);
int (*ptr)(void) = answer;
int call(void) { return answer(); }
"""


def inputs():
    compile_c("both.o", BOTH, "-fPIC")
    compile_c("changed.o", BOTH.replace("37", "36"), "-fPIC")
    compile_c("scalar.o", "int count=42;", "-fPIC")
    compile_c("public.o", PUBLIC, "-fPIC")
    compile_c("client.o", SHARED, "-fPIC")
    compile_c("record.o", DATA, "-fPIC")
    compile_c("local.o", PUBLIC.replace("int answer", "static int answer") +
              "int call(void) {return answer();}", "-fPIC")
    compile_c("main.o", "extern int count; int main(void){return count;}", "-fPIE")
    Path("api.map").write_text("API { global: *; };")
    assemble("combined", ENTRY)
    assemble("copy", ENTRY.replace("    call answer@PLT\n", "").replace("    add %eax, %edi\n", ""))
    assemble("call", ENTRY.replace("mov count(%rip), %edi\n    add", "mov"))
    assemble("got", ENTRY.replace("call answer@PLT", "call *answer@GOTPCREL(%rip)"))
    assemble("self", SELF)


def shared(name):
    return ["-shared", "-soname", name]


def compare(ref, path, opts, libs=(), *, fail=None, steps=4096):
    extra = ["--against", *libs] if libs else []
    run(ref, "--compare-publication", path, "--max-steps", str(steps), *opts, *extra, failure=fail)


def exercise(ref, tools, directory, mode, versioned, relro):
    root = Path(directory)
    root.mkdir()
    flags = ["--hash-style=both", "-z", mode, "-z", relro]
    version = ["--version-script=api.map"] if versioned else []
    for name, tool in tools:
        d = root/name
        d.mkdir()
        for lib in ("both", "scalar", "record", "public"):
            build(tool, ref, d/(lib+".so"), [*flags, *shared(lib+".so"), *version, lib+".o"])
        for obj, lib in (("copy", "scalar"), ("combined", "both"), ("got", "both"),
                         ("self", "record"), ("call", "public")):
            args = [*flags, *PIE, obj+".o"]
            so = lib+".so"
            build(tool, ref, d/obj, [*args, d/so])
            execute(d/obj)
            compare(ref, d/obj, [*args, root/"lean"/so], [d/so])
        for lib in ("both", "public"):
            so = lib+".so"
            compare(ref, d/so, [*flags, *shared(so), *version, lib+".o"])
        args = [*flags, "-rpath", "$ORIGIN", *shared("client.so"), "client.o"]
        build(tool, ref, d/"client.so", [*args, d/"public.so"])
        compare(ref, d/"client.so", [*args, root/"lean/public.so"], [d/"public.so"])
        args = [*flags, *shared("local.so"), "local.o"]
        build(tool, ref, d/"local.so", args)
        compare(ref, d/"local.so", args)
        for so in ("client.so", "local.so"):
            value = run(sys.executable, "-c",
                        "import ctypes as c, sys; lib=c.CDLL(sys.argv[1]); print(lib.call())",
                        (d/so).resolve())
            require(value.strip() == "42", (d, so, value))
        args = [*flags, *PIE, "--glibc", "main.o", root/"lean/scalar.so"]
        if name == "lean":
            build(ref, ref, root/"app", args)
            execute(root/"app", 42, {"LD_LIBRARY_PATH": str(d.resolve())})
        compare(ref, root/"app", args, [d/"scalar.so"])


def aliases(ref, tools):
    # An unused twin may be absent from the executable. The DSO then
    # reads its own storage and misses the update to the COPY.
    compile_c("alias.o", """
        int count = 41;
        extern int twin __attribute__((alias("count")));
        int read_twin(void) { return twin; }
    """, "-fPIC")
    assemble("update", """.text
.globl _start
_start:
    incl count(%rip)
    call read_twin@PLT
    mov %eax, %edi
    mov $60, %eax
    syscall
""")
    flags = ["--hash-style=both", "-z", "norelro"]
    root = Path("delayed")
    args = [*flags, *PIE, "update.o"]
    for name, tool in tools:
        d = root/name
        app, lib = d/"update", d/"alias.so"
        build(tool, ref, lib, [*flags, *shared("alias.so"), "alias.o"])
        build(tool, ref, app, [*args, lib])
        exported = bool(dynsym(app.read_bytes(), b"twin"))
        if name == "lean":
            require(exported, "missing alias in reference")
        execute(app, 42 if exported else 41)
        compare(ref, app, [*args, root/"lean/alias.so"], [lib],
                fail=None if exported else "invalid COPY binding")


def negative(ref):
    root = Path("delayed")
    native = root/"bald"
    flags = ["--hash-style=both", "-z", "lazy", "-z", "norelro"]
    ref_lib = root/"lean/both.so"
    args = [*flags, *PIE, "combined.o", ref_lib]
    other, app = native/"both.so", native/"combined"
    fail = "uncaught exception"
    changed = Path("changed")
    image = app.read_bytes()
    sec = sections(image)
    row, = dynsym(image, b"count")
    reloc, site, kind, _, _ = next(rela_entries(image, sec, ".rela.dyn"))
    require(kind == 5, site)
    _, got, _, _, _ = next(rela_entries(image, sec, ".rela.plt"))
    # Keep DT_NEEDED untouched. Break the PC32, call, cold trampoline,
    # symbol size, physical COPY and its addend separately.
    for p in [sec[".text"][0]+7, sec[".text"][0]+1, at(image, got),
              row+16, row+8, reloc, reloc+8, reloc+16]:
        data = bytearray(image)
        data[p] ^= 1
        changed.write_bytes(data)
        compare(ref, changed, args, [other], fail=fail)
    lib = other.read_bytes()
    row, = dynsym(lib, b"count")
    base = at(lib, struct.unpack_from("<Q", lib, row+8)[0])
    resolver, = dynsym(lib, b"answer")
    pc = at(lib, struct.unpack_from("<Q", lib, resolver+8)[0])
    for p in [base, row+16, resolver+4, pc+3]:
        data = bytearray(lib)
        data[p] ^= 1
        changed.write_bytes(data)
        compare(ref, app, args, [changed], fail=fail)
    # A completely valid alternative provider can return a different
    # implementation even at the same relative code offset.
    build(ref, ref, "other.so", [*flags, *shared("both.so"), "changed.o"])
    compare(ref, app, args, ["other.so"], fail="different IFUNC executions")
    compare(ref, app, args, [other], steps=1, fail="incomplete lazy resolver")
    compare(ref, native/"local.so", [*flags, *shared("local.so"), "local.o"],
            steps=1, fail="incomplete eager resolver")
    data = bytearray((native/"record.so").read_bytes())
    pos, _, kind, _, _ = next(rela_entries(data, sections(data), ".rela.dyn"))
    require(kind == 1, kind)
    data[pos+16] = 8
    changed.write_bytes(data)
    compare(ref, native/"self", [*flags, *PIE, "self.o", root/"lean/record.so"], [changed], fail=fail)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path, required=True)
    args = parser.parse_args()
    ref = args.reference.resolve()
    tools = [("lean", ref), ("gnu", "ld.bfd"), ("lld", "ld.lld"), ("bald", args.bald.resolve())]
    with tempfile.TemporaryDirectory() as temporary, chdir(temporary):
        inputs()
        exercise(ref, tools, "delayed", "lazy", False, "norelro")
        exercise(ref, tools, "immediate", "now", True, "relro")
        aliases(ref, tools)
        negative(ref)
    print("Verified mixed COPY and IFUNC publications across Lean, GNU, LLD and Bald")


if __name__ == "__main__":
    main()
