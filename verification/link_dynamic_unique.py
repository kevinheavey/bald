"""Compare GNU unique data, C++ inline groups and duplicate group elimination."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import sys
import tempfile

from link_dynamic_admission import dlopen, link, status
from link_dynamic_archives import PIE, inputs
from link_dynamic_ifunc import dynsym
from link_reference_tools import assemble, require, run


def unique(name, value, *, binding="gnu_unique_object", reference=True):
    return assemble(name, f"""
.data
.globl uniq
.type uniq,@{binding}
uniq: .long {value}
.size uniq,4
""" + ("""
.text
.globl answer
.type answer,@function
answer: mov uniq@GOTPCREL(%rip),%rax
mov (%rax),%eax
ret
.size answer,.-answer
""" if reference else ""))


def cpp(name, function, value, helper, weak=False):
    options = ["-fno-gnu-unique"] if weak else []
    if not helper:
        options.append("-fno-asynchronous-unwind-tables")
    read = "inline __attribute__((noinline)) int read_value(){return uniq;}" if helper else ""
    run("g++", "-x", "c++", "-std=c++17", "-O2", "-fPIC", "-fno-exceptions",
        *options, "-c", "-o", name+".o", "-",
        source=f'inline int uniq={value}; {read}\nextern "C" int {function}()'
               '{return '+("read_value()" if helper else "uniq")+';}\n')
    return name+".o"


def symbol(path, name, info):
    image = Path(path).read_bytes()
    off, = dynsym(image, name.encode())
    require(image[off+4] == info and struct.unpack_from("<Q", image, off+16)[0] == 4,
            (path, name, info, image[off+4]))
    return off


def groups(ref, tools):
    single = unique("solo", 42)
    inline = cpp("inline", "answer", 42, False)
    for i, (helper, weak) in enumerate([(False, False), (True, False), (True, True)]):
        a = cpp(f"a{i}", "answer", 42, helper, weak)
        b = cpp(f"b{i}", "other", 19, helper, weak)
        cases = [([a, b], 42), ([b, a], 19)]
        if i == 0:
            cases.extend([([inline], 42), ([single], 42)])
        for j, (objects, want) in enumerate(cases):
            for gc in [False, True]:
                args = [*(["--gc-sections"] if gc else []), "-shared", "-soname", "inline.so", *objects]
                for k, tool in enumerate(tools):
                    name = f"{i}-{j}-{gc}-{k}.so"
                    run(*tool, "-o", name, *args)
                    symbol(name, "uniq", 0x21 if weak else 0xa1)
                    if k == 0 and not weak:
                        require(Path(name).read_bytes()[7] == 3, name)
                    if ref == tool[0]:
                        run(ref, "--check", name, *args)
                    if len(objects) == 1:
                        require(dlopen(name) == str(want), (name, want))
                    else:
                        value = run("env", "-i", sys.executable, "-c",
                                    "import ctypes,sys; lib=ctypes.CDLL('./'+sys.argv[1]); "
                                    "print(lib.answer(), lib.other())", name)
                        require(value.strip() == f"{want} {want}", (tool, name, value, want))
    run(ref, "-o", "duplicate", "-shared", "-soname", "duplicate.so", single,
        unique("dupe", 17, reference=False), failure="multiple default definitions")
    # Invalid group headers, overlapping members, missing SHF_GROUP.
    b = bytearray(Path(inline).read_bytes())
    at = struct.unpack_from("<Q", b, 40)[0]
    index = next(i for i in range(struct.unpack_from("<H", b, 60)[0])
                 if struct.unpack_from("<I", b, at + 64*i+4)[0] == 17)
    group = struct.unpack_from("<Q", b, at + 64*index + 24)[0]
    member = struct.unpack_from("<I", b, group+4)[0]
    for off, value in [(group, 3), (group+4, 0), (at + 64*member + 8, 3)]:
        changed = b.copy()
        struct.pack_into("<I", changed, off, value)
        Path("bad.o").write_bytes(changed)
        run(ref, "-o", "bad.so", "-shared", "-soname", "bad.so", "bad.o", failure="group")


def provider(ref, tools):
    user = assemble("use", """
.text
.globl answer
.type answer,@function
answer: mov uniq@GOTPCREL(%rip),%rax
mov (%rax),%eax
ret
.size answer,.-answer
""")
    for i, tool in enumerate(tools):
        name = f"provider-{i}.so"
        args = ["--hash-style=both", "-z", "norelro", "-shared", "-soname", name, "solo.o"]
        run(*tool, "-o", name, *args)
        symbol(name, "uniq", 0xa1)
        run(ref, "--compare-publication", name, *args)
        exe = "use-"+str(i)
        link(ref, exe, *PIE, "main-bare.o", user, "--as-needed", name)
        require(status(exe) == 42, exe)
    for binding in ("object", "function"):
        b = bytearray(Path(name).read_bytes())
        off, = dynsym(b, b"uniq")
        if binding == "object":
            struct.pack_into("<H", b, off+6, 0)
            struct.pack_into("<Q", b, off+8, 0)
        else:
            b[off+4] = 0xa2
        Path("bad-provider.so").write_bytes(b)
        run(ref, "-o", "bad", *PIE, "main-bare.o", user, "bad-provider.so",
            failure="unsupported dynamic symbol")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path)
    options = parser.parse_args()
    ref = options.reference.resolve()
    tools = [[ref], ["ld.bfd"], ["ld.lld"]]
    if options.bald:
        tools.append([options.bald.resolve()])
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        inputs()
        groups(ref, tools)
        provider(ref, tools)
    print("Compared GNU unique and weak C++ groups, GC, exported bindings and provider lookup")


if __name__ == "__main__":
    main()
