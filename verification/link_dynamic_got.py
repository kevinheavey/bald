"""Exercise PIC GOT loads, indirect calls and jumps together with ordinary PLT calls."""

import argparse
from contextlib import chdir
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile

from link_dynamic import damaged, sections
from link_dynamic_objects import compile_c, link
from link_reference_tools import compare_file, require, run, versioned


CONSUMER = """
extern long cell, scale_value(long);
long *saved = &cell;
long *address(void) { return &cell; }
long tail(void) { return scale_value(cell+1); }
long compute(void) { return scale_value(cell)+scale_value(cell+1); }
"""

CHECK = """
import ctypes as c
import sys
x = c.CDLL(sys.argv[1])
x.address.restype = c.POINTER(c.c_long)
p = x.address()
q = c.POINTER(c.c_long).in_dll(x, 'saved')
assert c.addressof(p.contents) == c.addressof(q.contents)
print(p[0], x.compute(), x.standard(), x.tail())
q[0] += 1
print(p[0], x.compute(), x.standard(), x.tail())
"""

START = """
.text
.globl _start
_start:
    mov cell@GOTPCREL(%rip), %r12
    mov (%r12), %rdi
    inc %rdi
    call *scale_value@GOTPCREL(%rip)
    mov %eax, %edi
    mov $60, %eax
    syscall
"""

BASE = "long cell=20; long scale_value(long n){return 2*n;}"
MODES = [[], ["LD_BIND_NOW=1"], ["LD_BIND_NOT=1"]]


def relocations(data, name):
    pos, size = sections(data)[name]
    return list(struct.iter_unpack("<QQq", data[pos:pos+size]))


def symbol_name(data, ranges, index, dynamic=False):
    symbols, length = ranges[".dynsym" if dynamic else ".symtab"]
    strings, size = ranges[".dynstr" if dynamic else ".strtab"]
    require(0 < index < length // 24, index)
    off, = struct.unpack_from("<I", data, symbols+index*24)
    require(off < size, off)
    return data[strings+off:strings+size].split(b"\x00", 1)[0]


def check_got(ref, obj, path, args):
    # Decode each instruction independently and follow its signed offset.
    data = path.read_bytes()
    src = Path(obj).read_bytes()
    ranges = sections(data)
    got, width = ranges[".got"]
    relas = relocations(data, ".rela.dyn")
    require(len(relas) == 3 and relas[0][1] % 2**32 == 1 and width == 16, relas)
    slots = {p: k >> 32 for p, k, a in relas if k % 2**32 == 6 and a == 0}
    require(list(slots) == [got, got+8] and len(set(slots.values())) == 2, slots)
    [(_, jump, _)] = relocations(data, ".rela.plt")
    require(jump >> 32 in slots.values() and jump >> 32 != relas[0][1] >> 32, jump)
    headers, = struct.unpack_from("<Q", src, 40)
    cursor, _ = ranges[".text"]
    fields = []
    targets = []
    inputs = sections(src)
    for i, (label, (pos, size)) in enumerate(inputs.items(), 1):
        if not label.startswith(".text.") or size == 0:
            continue
        alignment, = struct.unpack_from("<Q", src, headers+i*64+48)
        cursor = (cursor+alignment-1)//alignment*alignment
        for off, info, addend in relocations(src, ".rela"+label):
            kind = info % 2**32
            require(kind in [9, 41, 42] and addend == -4, (label, kind))
            p = cursor+off
            op = src[pos+off-2:pos+off]
            target = p+4+struct.unpack_from("<i", data, p)[0]
            require(data[p-2:p] == op and target in slots, (op, target))
            name = symbol_name(src, inputs, info >> 32)
            require(symbol_name(data, ranges, slots[target], True) == name, (name, target))
            if op in [b"\xff\x15", b"\xff\x25"]:
                require(slots[target] == jump >> 32, (op, target))
            targets.append(target)
            fields.append(p-ranges[".text"][0])
        cursor += size
    require(len(fields) > 2 and set(targets) == set(slots), fields)
    # The loader overwrites the slots, whose relocations give the values.
    for label, delta in [(".text", fields[0]-1), (".text", fields[-1]),
                         (".rela.dyn", 24), (".rela.dyn", 24+12), (".rela.plt", 12)]:
        damaged(ref, path, args, label, delta, "link-reference: ")


def shared(ref, tools, cc):
    run(cc, "-O2", "-fPIC", "-fno-plt", "-ffunction-sections", "-x", "c", "-c",
        "-o", "uses.o", "-", source=CONSUMER)
    compile_c(cc, "normal.o", "extern long scale_value(long); long standard(void){return scale_value(21);}")
    for internal in [False, True]:
        args = ["-rpath", "$ORIGIN", "-shared", "-soname", "use.so", "uses.o", "normal.o",
                "base.o" if internal else "base.so"]
        for name, tool in tools:
            out = Path(f"{name}-{internal}.so").resolve()
            if tool == ref:
                link(ref, out, args)
                check_got(ref, "uses.o", out, args)
            else:
                run(tool, "-o", out, *args)
            for mode in MODES:
                for preload, expected in [([], "20 82 42 42\n21 86 42 44\n"),
                                          ([f"LD_PRELOAD={Path('other.so').resolve()}"],
                                           "10 63 63 33\n11 69 63 36\n")]:
                    value = run("env", "-i", *mode, *preload, sys.executable, "-c", CHECK, out)
                    require(value == expected, (name, internal, mode, preload, value))


def program(ref, tools):
    args = ["-rpath", "$ORIGIN", "-pie", "--dynamic-linker", "/lib64/ld-linux-x86-64.so.2"]
    for option in ["yes", "no"]:
        run("as", "--64", "-mrelax-relocations="+option, "-o", "start.o", "-", source=START)
        types = [info % 2**32 for _, info, _ in relocations(Path("start.o").read_bytes(), ".rela.text")]
        require(types == ([42, 41] if option == "yes" else [9, 9]), types)
        for name, tool in tools:
            out = Path(f"pie-{name}-{option}").resolve()
            flags = [*args, "start.o", "base.so"]
            if tool == ref:
                link(ref, out, flags)
                rels = run("readelf", "-Wr", out)
                require("JUMP_SLOT" not in rels and rels.count("GLOB_DAT") == 2 and
                        "cell@API" in rels and "scale_value@API" in rels, rels)
            else:
                run(tool, "-o", out, *flags)
            for mode in [{}, {"LD_BIND_NOW": "1"}]:
                p = subprocess.run([out], cwd="/", env=mode, capture_output=True, timeout=10)
                require((p.returncode, p.stdout, p.stderr) == (42, b"", b""), p)
    # An addend that does not belong to the end of the instruction gives it another address.
    source = Path("start.o").read_bytes()
    table, _ = sections(source)[".rela.text"]
    for pos, name in [(table+16, "cell"), (table+24+16, "scale_value")]:
        broken = bytearray(source)
        broken[pos] ^= 1
        Path("bad.o").write_bytes(broken)
        flags = [*args, "bad.o", "base.so"]
        run(ref, "-o", "bad", *flags)
        run(ref.with_name("SystemLinkRunMain"), "operands", "bad", *flags,
            failure=f"an instruction loads another address than that of {name}")


def compare(ref, tools, cc):
    # Follow both the lazy stub in Lean and Bald and GNU ld's shorter
    # jump through the function's existing GLOB_DAT slot.
    start = START.replace("mov %eax, %edi", "mov %rax,%rdi; call scale_value@PLT; mov %eax,%edi")
    run("as", "--64", "-o", "mixed.o", "-", source=start)
    run(cc, "-O2", "-fPIC", "-fno-plt", "-x", "c", "-c", "-o", "calls.o", "-", source=CONSUMER)
    for name, tool in tools:
        for binding in ["lazy", "now"]:
            flags = ["-z", binding, "-rpath", "$ORIGIN"]
            args = [*flags, "-pie", "--dynamic-linker", "/lib64/ld-linux-x86-64.so.2",
                    "mixed.o", "base.so"]
            out = Path(f"mixed-{name}-{binding}").resolve()
            run(tool, "-o", out, *args)
            compare_file(ref, out, *args)
            rels = run("readelf", "-Wr", out)
            require(("JUMP_SLOT" in rels) == (name != "gnu"), rels)
            for mode in [{}, {"LD_BIND_NOW": "1"}, {"LD_BIND_NOT": "1"}]:
                p = subprocess.run([out], cwd="/", env=mode, capture_output=True, timeout=10)
                require((p.returncode, p.stdout, p.stderr) == (84, b"", b""), p)
            # A different valid GOT word must fail even though both
            # relocations and the complete dependency group still verify.
            bad = bytearray(out.read_bytes())
            code = sections(bad)[".text"][0]
            old = code+7+struct.unpack_from("<i", bad, code+3)[0]
            dest = code+20+struct.unpack_from("<i", bad, code+16)[0]
            require(abs(old-dest) == 8, (old, dest))
            struct.pack_into("<i", bad, code+3, dest-code-7)
            Path("redirected").write_bytes(bad)
            compare_file(ref, "redirected", *args, failure="reference to `cell' differs")
            damaged(ref, out, args, ".text", 1, "changed caller instructions")
            dso = Path(f"shared-{name}-{binding}.so").resolve()
            args = [*flags, "-shared", "-soname", "client.so", "calls.o", "base.so"]
            run(tool, "-o", dso, *args)
            compare_file(ref, dso, *args)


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
            compile_c(cc, "base.o", BASE)
            compile_c(cc, "other.o", "long cell=10; long scale_value(long n){return 3*n;}")
            for name in ["base", "other"]:
                link(ref, name+".so", ["-shared", "-soname", name+".so", versioned("API"), name+".o"])
            shared(ref, tools, cc)
            program(ref, tools)
            compare(ref, tools, cc)
    print("Lean GOTPCREL, GOTPCRELX, REX_GOTPCRELX, slot sharing and cross-layout bindings passed")


if __name__ == "__main__":
    main()
