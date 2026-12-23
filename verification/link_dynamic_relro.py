"""Check real page permissions and PLT updates in RELRO and ordinary images."""

import argparse
from contextlib import chdir
import ctypes as ct
import os
from pathlib import Path
import struct
import sys
import tempfile

from dyn_lazy import writable
from dyn_native import loaded, sections
from link_dynamic_code import build, execute
from link_dynamic_got import relocations
from link_dynamic_objects import compile_c, link
from link_dynamic_tls_use import MIXED, PROBE
from link_libc import INTERP
from link_reference_tools import assemble, compare_file, driver_arguments, require, run


ROOT = """
.text
.globl total
.type total,@function
total:
    mov value@GOTPCREL(%rip),%rax
    mov (%rax),%edi
    jmp plus@PLT
.size total,.-total
init:
    incq local(%rip)
    incq initialized(%rip)
    ret
fini:
    decq local(%rip)
    ret
.data
.balign 8
.globl changes
.type changes,@object
initialized:
changes: .quad 5
.size changes,8
.bss
.balign 8
local: .zero 8
.section .data.rel.ro,"aw",@progbits
.balign 8
.globl saved
.type saved,@object
saved: .quad value
.size saved,8
.section .data.rel.ro.local,"aw",@progbits
.balign 8
.globl count
.type count,@object
count: .quad local
.size count,8
.section .init_array,"aw",@init_array
.quad init
.section .fini_array,"aw",@fini_array
.quad fini
"""

START = """
.text
.globl _start
_start:
    call total@PLT
    mov %eax,%edi
    mov $60,%eax
    syscall
"""


def observe(path, protected, eager):
    dl = ct.CDLL(None)
    dl.dlopen.argtypes = [ct.c_char_p, ct.c_int]
    dl.dlopen.restype = ct.c_void_p
    handle = dl.dlopen(os.fsencode(path), os.RTLD_LAZY)
    require(handle, path)
    lib = ct.CDLL(None, handle=handle)
    base = next(loaded(lib))[1]
    sec = sections(path)
    for name in [".dynamic", ".init_array", ".fini_array", ".data.rel.ro", ".got", ".data", ".bss"]:
        write = not protected or name in {".data", ".bss"}
        require(writable(base+sec[name][0]) == write, (path, name, write))
    [(slot, _, _)] = relocations(path.read_bytes(), ".rela.plt")
    require(writable(base+slot) == (not protected or not eager), (path, "slot", slot))
    value = ct.c_long.in_dll(lib, "value")
    ptr = ct.POINTER(ct.c_long).in_dll(lib, "saved")
    count = ct.POINTER(ct.c_long).in_dll(lib, "count")
    changes = ct.c_long.in_dll(lib, "changes")
    require(ct.addressof(ptr.contents) == ct.addressof(value) and ptr[0] == 40, "relocated pointer")
    require(count[0] == 1 and changes.value == 6, "initializer")
    changes.value += 1
    count[0] += 1
    before = ct.c_uint64.from_address(base+slot).value
    require(lib.total() == 42, "first call")
    after = ct.c_uint64.from_address(base+slot).value
    require((before == after) == eager, (path, "unexpected slot update"))
    ptr[0] += 1
    require(lib.total() == 43 and ct.c_uint64.from_address(base+slot).value == after, "hot call")
    require(count[0] == 2 and changes.value == 7, "mutable fields")
    require(dl.dlclose(ct.c_void_p(handle)) == 0, "finalizer")


def redirected(ref, out, args):
    data = out.read_bytes()
    sec = sections(out)
    # The GOT/PLT operands are untouched in each case. The first direct
    # reference is to a private BSS byte named through a relocated pointer.
    # The second has a dynamic definition at the same address.
    displacement = data.index(bytes.fromhex("48 ff 05"), sec[".text"][1])+3
    rows = relocations(data, ".rela.dyn")
    [pointer] = [i for i, (_, kind, value) in enumerate(rows)
                 if kind == 8 and value == sec[".bss"][0]]
    for offset in [displacement, displacement+7, sec[".rela.dyn"][1]+24*pointer+16]:
        changed = bytearray(data)
        changed[offset] ^= 1
        Path("moved").write_bytes(changed)
        compare_file(ref, "moved", *args, failure="wrap.o:")


def inspect(ref, out, args, protected, eager):
    data = out.read_bytes()
    phoff, = struct.unpack_from("<Q", data, 32)
    count, = struct.unpack_from("<H", data, 56)
    headers = [p for p in range(phoff, phoff+count*56, 56)
               if struct.unpack_from("<I", data, p)[0] == 0x6474e552]
    require(len(headers) == int(protected), (out, headers))
    if not protected:
        return
    [p] = headers
    size, mem = struct.unpack_from("<QQ", data, p+32)
    start, = struct.unpack_from("<Q", data, p+16)
    # The loader only protects whole pages.
    require(0 < size <= mem and start % 4096 == mem % 4096 == 0, (out, start, size, mem))
    [(slot, _, _)] = relocations(data, ".rela.plt")
    require(start <= slot and slot+8 <= start+mem if eager else slot >= start+mem, (out, slot))
    # Another kind of header, another page, and a last page that is not whole.
    for kind, address, extent in [(0x6474e550, start, mem), (0x6474e552, start+4096, mem), (0x6474e552, start, mem-1)]:
        modified = bytearray(data)
        struct.pack_into("<I", modified, p, kind)
        struct.pack_into("<Q", modified, p+16, address)
        struct.pack_into("<Q", modified, p+40, extent)
        Path("bad").write_bytes(modified)
        compare_file(ref, "bad", *args, failure="link-reference: ")
    if not eager:
        modified = bytearray(data)
        struct.pack_into("<Q", modified, p+40, mem+4096)
        Path("bad").write_bytes(modified)
        compare_file(ref, "bad", *args, failure="link-reference: ")


def applications(ref, mode, lib):
    flags = ["-z", mode, "-z", "relro", "-rpath", "$ORIGIN"]
    libc = driver_arguments("gcc", "-pie", "libc.o", lib)
    for kind, inputs in [("free", ["-pie", "--dynamic-linker", INTERP, "free.o", lib]), ("libc", libc)]:
        out = Path(kind+"-"+mode)
        args = [*inputs, *flags, "-rpath-link", "."]
        link(ref, out, args)
        require("GNU_RELRO" in run("readelf", "-Wl", out), out)
        execute(out, False)


def templates(ref):
    run("gcc", "-fPIC", "-x", "c", "-c", "-o", "tls.o", "-",
        source="__thread int x = 37; __thread int y __attribute__((aligned(64)));")
    link(ref, "tls.so", ["-shared", "-soname", "tls.so", "-z", "relro", "tls.o"])
    obj = assemble("mixed", MIXED)
    for mode in ["now", "lazy"]:
        path = Path("tls-"+mode+".so")
        args = ["-z", mode, "-z", "relro", "-rpath", "$ORIGIN", "-shared", "-soname", "use.so"]
        link(ref, path, [*args, obj, "tls.so"])
        run(sys.executable, "-c", PROBE, path.resolve(), "37", "1")


def test(ref, tools):
    compile_c("gcc", "dep.o", "long value = 40; int plus(int x) {return x+2;}")
    link(ref, "dep.so", ["-z", "relro", "-shared", "-soname", "dep.so", "dep.o"])
    assemble("wrap", ROOT)
    assemble("free", START)
    compile_c("gcc", "libc.o", "extern int total(void); int main(void) {return total();}")
    for name, tool in tools:
        for protection in ["relro", "norelro"]:
            for mode in ["now", "lazy"]:
                protected = protection == "relro"
                soname = f"{name}-{mode}-{protection}.so"
                out = Path(soname)
                args = ["-z", protection, "-z", mode, "-rpath", "$ORIGIN",
                        "-shared", "-soname", soname, "wrap.o", "dep.so"]
                build(tool, ref, out, args)
                run("env", "-u", "LD_BIND_NOW", "-u", "LD_BIND_NOT", sys.executable, __file__,
                    "--observe", out.resolve(), protection, mode)
                compare_file(ref, out, *args)
                other = "lazy" if mode == "now" else "now"
                compare_file(ref, out, *args, "-z", other, failure="bound at a different time")
                compare_file(ref, out, *args, "-z", "norelro" if protected else "relro", failure="protect")
                if protected:
                    # Protection that ends early or covers writable data.
                    data = bytearray(out.read_bytes())
                    first = struct.unpack_from("<Q", data, 32)[0]
                    head, = [p for p in range(first, first+56*struct.unpack_from("<H", data, 56)[0], 56)
                             if struct.unpack_from("<I", data, p)[0] == 0x6474e552]
                    size = struct.unpack_from("<Q", data, head+40)[0]
                    for changed, reason in ((0, "protect"), (size+0x3000, "RELRO segment")):
                        struct.pack_into("<Q", data, head+40, changed)
                        Path("shrunk").write_bytes(data)
                        compare_file(ref, "shrunk", *args, failure=reason)
                if protected and mode == "lazy":
                    redirected(ref, out, args)
                if tool == ref:
                    inspect(ref, out, args, protected, mode == "now")
                    compare_file(ref, out, "-z", "norelro", "-z", "lazy", *args)
                    if protected:
                        applications(ref, mode, out)
    # The protected payload itself spans multiple pages. End padding
    # must be mapped even when the DSO has no mutable data.
    obj = assemble("large", """
.section .data.rel.ro,"aw",@progbits
.balign 4096
.globl many
.type many,@object
many: .quad value
      .zero 4096
.size many,.-many
""")
    args = ["-z", "relro", "-rpath", "$ORIGIN", "-shared", "-soname", "large.so", obj, "dep.so"]
    link(ref, "large.so", args)
    lib = ct.CDLL(str(Path("large.so").resolve()))
    base = next(loaded(lib))[1]
    many = ct.c_void_p.in_dll(lib, "many")
    require(ct.c_long.from_address(many.value).value == 40, "bad protected pointer")
    for site in [ct.addressof(many), ct.addressof(many)+4096, base+sections("large.so")[".dynamic"][0]]:
        require(not writable(site), site)
    run(ref, "-o", "bad-option", "-z", "unknown", *args, failure="usage:")
    templates(ref)


def main():
    if len(sys.argv) == 5 and sys.argv[1] == "--observe":
        observe(Path(sys.argv[2]), sys.argv[3] == "relro", sys.argv[4] == "now")
        return
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path)
    args = parser.parse_args()
    ref = args.reference.resolve()
    tools = [("lean", ref), ("bfd", "ld.bfd"), ("lld", "ld.lld")]
    if args.bald:
        tools.append(("bald", args.bald.resolve()))
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        test(ref, tools)
    print("Lean RELRO matched glibc page permissions, slot updates, relocated data and callback arrays")


if __name__ == "__main__":
    main()
