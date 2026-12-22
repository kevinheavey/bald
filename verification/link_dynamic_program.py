"""Joint publication of functions, objects, pointers and both sides of a dependency diamond."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import sys
import tempfile

from link_dynamic import sections
from link_dynamic_scope import execute
from link_libc import INTERP
from link_reference_tools import assemble, require, run


LEAF = """
.text
.globl one, two
.type one,@function
.type two,@function
one: mov $2,%eax; ret
.size one,.-one
two: mov $1,%eax; ret
.size two,.-two
.symver one,inc@@VER2,remove
.symver two,inc@VER1,remove
.data
.globl count, mirror, other
.type count,@object
.type mirror,@object
.type other,@object
count:
mirror: .quad 40
other: .quad 12
.size count,8
.size mirror,8
.size other,8
"""

PLAIN = """
.text
.globl probe, again
.type probe,@function
.type again,@function
probe: mov value@GOTPCREL(%rip),%rax; mov (%rax),%rax; ret
.size probe,.-probe
again: jmp probe@PLT
.size again,.-again
.data
.globl anchor, value
.hidden value
.type anchor,@object
.type value,@object
anchor: .quad 1
value: .quad 42
.size anchor,16
.size value,8
.section .data.rel.ro,"aw"
.globl ptr
.type ptr,@object
ptr: .quad value, probe, anchor+8
.size ptr,24
.section .note.GNU-stack,"",@progbits
"""

LEFT = """
.text
.globl calc, prev
.type calc,@function
.type prev,@function
calc: sub $8,%rsp
      call inc@PLT
      mov count@GOTPCREL(%rip),%rdi
      add (%rdi),%rax
      add $8,%rsp
      ret
.size calc,.-calc
prev: sub $8,%rsp
      call *inc@GOTPCREL(%rip)
      add $8,%rsp
      jmp old@PLT
.size prev,.-prev
.symver old,inc@VER1
.data
.globl ptr, n
.type ptr,@object
.type n,@object
ptr: .quad count,inc,old,other+4,n,.Lprivate
.size ptr,.-ptr
n: .quad 42
.size n,8
.Lprivate: .quad 27
.bss
.globl scratch
.type scratch,@object
scratch: .zero 256
.size scratch,256
"""

RIGHT = """
extern long inc(void), other;
long *extra = &other;
long adjust(void) {return inc() + *extra;}
"""

START = """
.text
.globl _start
_start:
    call *adjust@GOTPCREL(%rip)
    cmp $14,%eax
    jne 1f
    call prev@PLT
    cmp $1,%eax
    jne 1f
    call calc@PLT
    mov %eax,%edi
    jmp 2f
1:  mov $1,%edi
2:  mov $60,%eax
    syscall
"""

OBSERVE = """
import ctypes as c
import sys
lib = c.CDLL(sys.argv[1])
p, new, old, off, local, private = (c.c_void_p * 6).in_dll(lib, 'ptr')
def addr(name):
    return c.addressof(c.c_long.in_dll(lib, name))
f = c.CFUNCTYPE(c.c_long)
assert p == addr('count') == addr('mirror')
assert off == addr('other')+4 and local == addr('n')
assert c.c_long.from_address(private).value == 27
assert new != old and (f(new)(), f(old)()) == (2, 1)
assert not any((c.c_ubyte * 256).in_dll(lib, 'scratch'))
print(lib.calc(), lib.prev())
"""

UNITS = [
    ("leaf.so", "leaf.o", [], []),
    ("left.so", "left.o", ["leaf.so"], []),
    ("right.so", "right.o", ["leaf.so"], []),
    ("app", "start.o", ["left.so", "right.so"], ["leaf.so"]),
]


def inputs(cc):
    assemble("leaf", LEAF)
    assemble("left", LEFT)
    assemble("start", START)
    run(cc, "-O2", "-fPIC", "-fno-plt", "-x", "c", "-c", "-o", "right.o", "-", source=RIGHT)
    Path("leaf.so.map").write_text("VER1 { global: mirror; }; VER2 { global: count; other; } VER1;")
    Path("left.so.map").write_text("LEFT { global: calc; prev; ptr; n; scratch; };")
    Path("right.so.map").write_text("RIGHT { global: adjust; extra; };")


def options(name, now, style, protection="relro"):
    args = ["--gc-sections", "--as-needed", "--hash-style="+style, "-z", now,
            "-z", protection, "-rpath", "$ORIGIN"]
    if name == "app":
        return args + ["-pie", "--dynamic-linker", INTERP]
    return args + ["-shared", "-soname", name, "--version-script="+name+".map"]


def tree(directory, tool, ref, driver, now, style, baseline):
    directory.mkdir()
    with chdir(directory):
        inputs("gcc")
        prefix = ["--flavor", driver]
        for name, obj, direct, runtime in UNITS:
            args = options(name, now, style)
            argv = [*args, obj, *direct]
            if tool == ref:
                extra = ["--runtime", *runtime] if runtime else []
                run(ref, *prefix, "-o", name, *argv, *extra)
            else:
                flags = prefix if tool != driver else []
                extra = ["-rpath-link", "."] if runtime else []
                run(tool, *flags, "--eh-frame-hdr", "-o", name, *argv, *extra)
            compare = [*args, obj, *(baseline/x for x in direct)]
            if runtime:
                compare.extend(["--runtime", *(baseline/x for x in runtime)])
            if direct:
                compare.extend(["--against", *runtime, *reversed(direct)])
            run(ref, *prefix, "--compare-publication", name, *compare)
            if name == "left.so" and now == "lazy":
                edits(ref, prefix, compare)
        execute(Path("app"))
        require(run(sys.executable, "-c", OBSERVE, "./left.so").strip() == "42 1", directory)


def edits(ref, prefix, args):
    # These changes still leave the same set of symbol lookups. Check
    # those lookups separately to isolate the input-to-slot relation.
    image = Path("left.so").read_bytes()
    table = sections(image)
    text = table[".text"][0]
    data = table[".data"][0]
    rela, length = table[".rela.dyn"]
    records = list(range(rela, rela+length, 24))

    def check(buf, reason):
        Path("edit").write_bytes(buf)
        run(ref, *prefix, "--compare-scope", "edit", *args)
        run(ref, *prefix, "--compare-publication", "edit", *args, failure=reason)

    # Bytes replaced by RELA are immaterial. The literal at 'n' is not.
    for offset, reason in [(data, None), (data+48, "different contribution"),
                           (text+16, "different contribution")]:
        buf = bytearray(image)
        buf[offset] ^= 1
        check(buf, reason)

    def kind(row):
        return struct.unpack_from("<I", image, row+8)[0]

    def target(pos):
        return struct.unpack_from("<i", image, pos)[0]+pos+4

    # The near branch now reaches the other version, then a load
    # targets the wrong GOT word. All stubs and slots remain valid.
    for field, other in [(text+5, text+39), (text+12, text+30)]:
        buf = bytearray(image)
        struct.pack_into("<i", buf, field, target(other)-field-4)
        check(buf, "relocation does not select the input target")

    # Swap complete absolute targets but leave their sites unchanged.
    first, second = [pos for pos in records if kind(pos) == 1][:2]
    buf = bytearray(image)
    buf[first+8:first+24], buf[second+8:second+24] = buf[second+8:second+24], buf[first+8:first+24]
    check(buf, "relocation does not select the input target")
    relative, = [pos for pos in records if kind(pos) == 8]
    buf = bytearray(image)
    buf[relative+16] ^= 8
    check(buf, "relocation does not select the input target")

    # Keep the address and version but change the size of a definition.
    start, size = table[".dynsym"]
    for pos in range(start+24, start+size, 24):
        if struct.unpack_from("<Q", image, pos+16)[0] in (24, 48, 256):
            buf = bytearray(image)
            buf[pos+16] ^= 1
            check(buf, "dynamic symbols or versions differ")


def unversioned(ref, bald):
    # Force the non-relaxable GOT encoding so the private word needs a
    # load-bias relocation, independently of the exported pointer.
    run("as", "--64", "-mrelax-relocations=no", "-o", "plain.o", source=PLAIN)
    tools = [[ref], ["ld.bfd"], ["ld.lld"]]
    if bald:
        tools += [[bald, "--flavor", driver] for driver in ["ld.bfd", "ld.lld"]]
    for i, cmd in enumerate(tools):
        for protect, pack in [("relro", "pack-relative-relocs"), ("norelro", "nopack-relative-relocs")]:
            args = ["-z", protect, "-z", pack, "--hash-style=sysv", "-shared",
                    "-soname", "plain.so", "plain.o"]
            out = Path(f"plain-{i}-{protect}.so")
            run(*cmd, "-o", out, *([] if cmd == [ref] else ["--no-relax"]), *args)
            run(ref, "--compare-publication", out, *args)
            run(ref, "--compare-publication", out, "-z", "relro" if protect == "norelro" else "norelro",
                *args[2:], failure="GNU_RELRO coverage differs")
            require(run(sys.executable, "-c", """
import ctypes as c
import sys
o = c.CDLL(sys.argv[1])
cell, fn, last = (c.c_void_p * 3).in_dll(o, 'ptr')
assert cell == last == c.addressof(c.c_long.in_dll(o, 'anchor'))+8
assert c.CFUNCTYPE(c.c_long)(fn)() == o.again()
print(o.again())
""", str(out.resolve())).strip() == "42", out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path)
    args = parser.parse_args()
    ref = args.reference.resolve()
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        unversioned(ref, args.bald.resolve() if args.bald else None)
        for driver in ("ld.bfd", "ld.lld"):
            for now, style in [("lazy", "both"), ("now", "gnu")]:
                stem = driver+"-"+now
                baseline = Path("lean-"+stem).resolve()
                tree(baseline, ref, ref, driver, now, style, baseline)
                if args.bald:
                    tree(Path("bald-"+stem), args.bald.resolve(), ref, driver, now, style, baseline)
                tree(Path(stem), driver, ref, driver, now, style, baseline)
    print("Joint dynamic publication matched input calls, pointers, tables and transitive bindings")


if __name__ == "__main__":
    main()
