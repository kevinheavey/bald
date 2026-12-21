"""Load the Lean reference linker's ELF output in a fresh glibc process."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import sys
import tempfile

from link_reference import assemble, require, run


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


def damaged(ref, path, args, label, delta, reason):
    image = bytearray(Path(path).read_bytes())
    off, size = sections(image)[label]
    require(0 <= delta < size, (label, delta, size))
    image[off + delta] ^= 1
    Path("damaged").write_bytes(image)
    run(ref, "--check", "damaged", *args, failure=reason)


def observe(path, code, expected):
    result = run(sys.executable, "-c", "import ctypes as c, sys\nlib=c.CDLL(sys.argv[1])\n" + code,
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
        observe(out, "print(c.c_long.in_dll(lib,'left').value, c.c_long.in_dll(lib,'right').value, lib.answer())",
                "-4 64 71")
    bad = assemble("unsupported", ".bss\n.globl zero\nzero: .skip 8")
    run(ref, "-o", "bad.so", "-shared", "-soname", "bad.so", bad, failure="expected ordinary")
    require(not Path("bad.so").exists(), "published failed link")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path)
    args = parser.parse_args()
    ref = args.reference.resolve()
    bald = args.bald.resolve() if args.bald else None
    with tempfile.TemporaryDirectory() as root, chdir(root):
        exports(ref, bald)
    print("Dynamic reference ELF exports, dlopen and corruption checks passed")


if __name__ == "__main__":
    main()
