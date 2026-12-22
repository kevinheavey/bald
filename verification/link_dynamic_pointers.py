"""Compare local, weak and versioned data pointers at each actual offset."""

import argparse
from contextlib import chdir
from pathlib import Path
import sys
import tempfile

from link_dynamic import sections
from link_dynamic_code import address, build
from link_dynamic_objects import link
from link_dynamic_relr import DENSE, PACK, PLAIN
from link_dynamic_versions import PROVIDER
from link_reference_tools import assemble, at, rela_entries, require, run


ROOT = """
.text
.globl wrapper
.type wrapper,@function
wrapper: jmp op@PLT
.size wrapper,.-wrapper
private_fn: mov $42,%eax
    ret
.bss
.balign 8
.globl storage
.type storage,@object
storage:
zero: .zero 16
.size storage,.-storage
.data
.balign 8
.globl saved
.type saved,@object
saved:
    .quad bytes+1,bytes+3,private_fn,zero+8
    .quad old_offset,offset,offset+4,optional_field
.size saved,.-saved
bytes: .quad 0x0807060504030201
    .quad 0x12345678
.section .data.rel.ro,"aw",@progbits
.balign 8
.globl sealed
.type sealed,@object
sealed:
    .quad bytes,private_fn,zero,offset
.size sealed,.-sealed
.symver old_offset,offset@API_1
.weak optional_field
"""

CHECK = """
import ctypes as c, os, sys
lib = c.CDLL(sys.argv[1], mode=os.RTLD_LAZY)
a = (c.c_void_p * 8).in_dll(lib, "saved")
b = (c.c_void_p * 4).in_dll(lib, "sealed")
zero = (c.c_long * 2).in_dll(lib, "storage")
assert a[0] == b[0]+1 and a[1] == b[0]+3 and c.string_at(b[0],8) == bytes(range(1,9))
assert a[2] == b[1] and c.CFUNCTYPE(c.c_int)(a[2])() == 42
assert a[3] == b[2]+8 == c.addressof(zero)+8
assert list(zero) == [0,0]
assert c.c_long.from_address(a[4]).value == 1
assert c.c_long.from_address(a[5]).value == 7
assert b[3] == a[5] and a[6] == a[5]+4 and a[7] is None
before = list(a), list(b)
assert lib.wrapper(38) == lib.wrapper(38) == 42
assert (list(a),list(b)) == before
"""

API = "libapi.so"
LIB = "librefs.so"
LINK = ["-rpath", "$ORIGIN", "-shared", "-soname", LIB, "root.o"]
REJECT = "different data, pointer target or placement"


def image(ref, name, tool, flags):
    base = Path(name)
    base.mkdir()
    args = ["-shared", "-soname", API, "--version-script=api.map", "provider.o"]
    build(tool, ref, base/API, args)
    build(tool, ref, base/LIB, [*flags, "-z", "relro", *LINK, base/API])
    for mode in [[], ["LD_BIND_NOW=1"], ["LD_BIND_NOT=1"]]:
        run("env", "-i", *mode, sys.executable, "-c", CHECK, (base/LIB).resolve())
    return base


def changed(ref, path, args, packed):
    data = path.read_bytes()
    base = address(path, "saved")
    entries = {site: pos for pos, site, *_ in rela_entries(data, sections(data), ".rela.dyn")}

    def test(pos, other=None, accepted=False):
        raw = bytearray(data)
        if other is None:
            raw[pos] ^= 1
        else:
            raw[pos:pos+8], raw[other:other+8] = data[other:other+8], data[pos:pos+8]
        Path("changed").write_bytes(raw)
        # All requesters, names, versions, addends and providers are unchanged.
        run(ref, "--compare-scope", "changed", *args)
        run(ref, "--compare-pointers", "changed", *args, failure=None if accepted else REJECT)

    # Exchange the two versioned import sites without changing the set of lookups.
    test(entries[base+32], entries[base+40])
    test(at(data, base+72))
    # An explicit addend supersedes the original cell. An implicit one does not.
    test(at(data, base+32), accepted=True)
    test(at(data, base), accepted=not packed)
    if not packed:
        test(entries[base]+16, entries[base+8]+16)
    test(entries[address(path, "sealed")+24], entries[base+32])


def coincident(ref):
    # At bias zero the second word agrees even if it is a constant.
    # Changing the load address makes the missing relocation observable.
    body = """
.data
.balign 8
.globl pair
.type pair,@object
pair: .quad cell,cell
cell: .quad 42
.size pair,.-pair
"""
    args = ["-shared", "-soname", "pair.so"]
    both = assemble("both", body)
    a = Path("both.so")
    link(ref, a, [*args, both])
    constant = str(address(a, "pair")+16)
    one = assemble("one", body.replace("cell,cell", "cell,"+constant))
    b = Path("one.so")
    link(ref, b, [*args, one])
    for source, other in [(one, a), (both, b)]:
        run(ref, "--compare-data", other, *args, source)
        run(ref, "--compare-pointers", other, *args, source, failure=REJECT)


def test(ref, tools):
    Path("api.map").write_text("API_1 {}; API_2 {} API_1;\n")
    assemble("provider", PROVIDER)
    assemble("root", ROOT)
    assemble("dense", DENSE)
    base = image(ref, "reference", ref, PACK)
    for name, tool in tools:
        for flags in [PACK, PLAIN]:
            other = image(ref, name+"-"+flags[1], tool, flags)
            opposite = PLAIN if flags == PACK else PACK
            args = [*opposite, *LINK, base/API, "--against", other/API]
            run(ref, "--compare-pointers", other/LIB, *args)
            if tool == ref:
                changed(ref, other/LIB, args, flags == PACK)
            standalone = ["-shared", "-soname", "dense.so", "dense.o"]
            build(tool, ref, other/"dense.so", [*flags, *standalone])
            run(ref, "--compare-pointers", other/"dense.so", *opposite, *standalone)
    coincident(ref)
    plain = assemble("empty", ".data\n.globl x\n.type x,@object\nx: .quad 1\n.size x,8")
    args = ["-shared", "-soname", "empty.so", plain]
    link(ref, "empty.so", args)
    run(ref, "--compare-pointers", "empty.so", *args, failure="expected data pointers")
    # The BSS target requires an independent anchor in the dynamic symbol table.
    obj = assemble("private", ROOT.replace(".globl storage", ".globl storage\n.hidden storage"))
    args = [*LINK[:-1], obj, base/API]
    link(ref, "private.so", args)
    run(ref, "--compare-pointers", "private.so", *args, "--against", base/API, failure=REJECT)


def main():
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
    print("Lean compared packed and explicit pointers, versioned targets and unchanged data bytes")


if __name__ == "__main__":
    main()
