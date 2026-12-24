"""Read packed ELF64 sites independently and check actual loader writes."""

import argparse
from contextlib import chdir
import ctypes as ct
from pathlib import Path
import struct
import sys
import tempfile

from dyn_native import loaded
from link_dynamic import damaged, sections
from link_dynamic_code import address, build, execute
from link_dynamic_got import relocations
from link_dynamic_objects import compile_c, link
from link_dynamic_relro import ROOT, START, observe
from link_libc import INTERP
from link_reference_tools import assemble, at, compare_file, hosted, refuse_flips, require, run, versioned


PACK = ["-z", "pack-relative-relocs"]
PLAIN = ["-z", "nopack-relative-relocs"]

# Fill one bitmap, start a second, leave a large gap and force another
# literal address. Only the final pointer has an odd site. Its addend is even.
DENSE = """
.data
.balign 8
.globl table
.type table,@object
table:
.rept 70
.quad target
.endr
.zero 520
.quad target+4
.byte 23
.quad target+1
target:
.quad 42
.size table,.-table
"""

C_MAIN = """
static int n = 37;
static int *volatile p = &n;
__attribute__((constructor)) static void start(void) { *p += 5; }
int main(void) { return *p; }
"""


def decode(path, present=True):
    data = path.read_bytes()
    sec = sections(data)
    offset, size = sec[".dynamic"]
    tags = dict(struct.iter_unpack("<QQ", data[offset:offset+size]))
    require((".relr.dyn" in sec) == present, path)
    if not present:
        require(not set(tags).intersection({35, 36, 37}), tags)
        return []
    start, n = sec[".relr.dyn"]
    require(n > 0 and (at(data, tags[36]), tags[35], tags[37]) == (start, n, 8), tags)
    sites = []
    for word, in struct.iter_unpack("<Q", data[start:start+n]):
        if word & 1:
            require(sites, "bitmap without a base")
            sites.extend(cursor+8*i for i in range(63) if word & (2 << i))
            cursor += 504
        else:
            sites.append(word)
            cursor = word+8
    require(sites == sorted(set(sites)), (path, sites))
    return sites


def pointers(ref, name, tool):
    path = Path(name+"-table.so")
    args = [*PACK, "-shared", "-soname", path.name, "table.o"]
    build(tool, ref, path, args)
    data = path.read_bytes()
    sec = sections(data)
    base = address(path, "table")
    target = base+1097
    sites = decode(path)
    require(sites == [base+8*i for i in range(70)]+[base+1080], (path, sites))
    require(relocations(data, ".rela.dyn") == [(base+1089, 8, target+1)], path)
    lib = ct.CDLL(str(path.resolve()))
    bias = next(loaded(lib))[1]
    for i, p in enumerate(sites):
        expected = target+(4 if i == 70 else 0)
        require(struct.unpack_from("<Q", data, at(data, p))[0] == expected, (path, p))
        require(ct.c_uint64.from_address(bias+p).value == bias+expected, (path, p))
    require(ct.c_uint64.from_address(bias+base+1089).value == bias+target+1, "odd-site RELA")
    require(ct.c_uint8.from_address(bias+base+1088).value == 23, "neighbor changed")
    if tool == ref:
        require(sec[".relr.dyn"][1] == 32, "unexpected packed size")
        # Exercise the modeled loader on the entire dense stream as well as glibc.
        compare_file(ref, path, *args)
        p, n = sec[".dynamic"]
        fields = [p+16*i+8 for i, (tag, _) in enumerate(struct.iter_unpack("<QQ", data[p:p+n]))
                  if tag in {35, 37}]
        refuse_flips(ref, path, args, [sec[".data"][0], sec[".relr.dyn"][0], sec[".relr.dyn"][0]+9, *fields],
                     ["two addresses for table.o:(.data)", "invalid packed relocations", "missing relocation for `.data'",
                      *["bad dynamic entry size or length"]*2])
        # Either form of the table gives the same pointers.
        compare_file(ref, path, *args, *PLAIN)


def mixed(ref, name, tool, mode):
    path = Path(f"{name}-{mode}.so")
    args = [*PACK, "-z", mode, "-z", "relro", "-rpath", "$ORIGIN",
            "-shared", "-soname", path.name, "root.o", "dep.so"]
    build(tool, ref, path, args)
    # The callback input sections only require byte alignment. GNU ld
    # can retain RELA for both even when it assigns even addresses.
    sites = decode(path)
    explicit = [a for a, k, _ in relocations(path.read_bytes(), ".rela.dyn") if k == 8]
    require(len(set(sites+explicit)) == len(sites)+len(explicit) == 3, (path, sites, explicit))
    if tool == ref:
        require(not explicit, "all three local slots are even")
    run("env", "-u", "LD_BIND_NOW", "-u", "LD_BIND_NOT", sys.executable, __file__,
        "--observe", path.resolve(), mode)
    compare_file(ref, path, *args)
    if tool == ref:
        # The alternative caller can use ordinary RELA and a different layout.
        other = Path("ordinary-"+mode+".so")
        link(ref, other, [*args, *PLAIN])
        compare_file(ref, other, *args)
        app = Path("app-"+mode)
        opts = [*PACK, "-z", mode, "-rpath", "$ORIGIN", "-pie", "--dynamic-linker",
                INTERP, "-rpath-link", ".", "entry.o", path]
        link(ref, app, opts)
        require(len(decode(app)) == 1, app)
        execute(app, False)


def local_got(ref):
    # Two instructions share the one locally bound GOT entry. A separate
    # even, unaligned site also carries the same target address.
    obj = assemble("local", """
.text
.globl locate
.type locate,@function
locate:
    mov private@GOTPCREL(%rip),%rax
    mov private@GOTPCREL(%rip),%rcx
    ret
.size locate,.-locate
.data
.balign 8
private: .quad 42
.short 0x1234
.globl saved
.type saved,@object
saved: .quad private
.size saved,8
""")
    path = Path("local.so")
    args = [*PACK, "-z", "relro", "-shared", "-soname", path.name, obj]
    link(ref, path, args)
    data = path.read_bytes()
    sec = sections(data)
    got, size = sec[".got"]
    saved = address(path, "saved")
    require(saved % 8 == 2 and size == 8 and decode(path) == sorted([got, saved]), sec)
    require(".rela.dyn" not in sec, "unexpected residual relocation")
    lib = ct.CDLL(str(path.resolve()))
    lib.locate.restype = ct.c_void_p
    target = lib.locate()
    require(ct.c_uint64.from_address(target).value == 42, "incorrect local GOT slot")
    require(ct.c_void_p.in_dll(lib, "saved").value == target, "unaligned implicit addend")
    damaged(ref, path, args, ".got", 0, "two addresses for local.o:(.data)")


def glibc(ref):
    packed = {}
    for obj, src in [("init.o", C_MAIN), ("empty.o", "int main(void){return 42;}")]:
        compile_c("gcc", obj, src)
        for flags in [PACK, PLAIN]:
            path = Path(obj+"-"+flags[1])
            link(ref, path, hosted(*flags, "-z", "relro", obj))
            sites = decode(path, flags == PACK)
            if flags == PACK:
                packed[obj] = len(sites)
            versions = run("readelf", "-WV", path)
            require(versions.count("GLIBC_ABI_DT_RELR") == int(flags == PACK), versions)
            execute(path, False)
    # The compiler's startup files have some of their own.
    require(packed["init.o"] == packed["empty.o"]+2, packed)
    # LLD's option alone does not ask for the version that glibc wants beside such a table.
    path = Path("raw-glibc")
    link(ref, path, hosted("--pack-dyn-relocs=relr", "init.o"))
    versions = run("readelf", "-WV", path)
    require(len(decode(path)) == packed["init.o"] and "GLIBC_ABI_DT_RELR" in versions, versions)
    execute(path, False)


def options(ref):
    raw = ["--pack-dyn-relocs=relr"]
    none = ["--pack-dyn-relocs", "none"]
    cases = [([], False), (PACK+PLAIN, False), (PLAIN+PACK, True),
             (PACK+none, True), (raw+PLAIN, True), (raw+none, False)]
    for i, (flags, packed) in enumerate(cases):
        path = Path(f"options-{i}.so")
        link(ref, path, [*flags, "-shared", "-soname", path.name, "table.o"])
        decode(path, packed)
        require(len(relocations(path.read_bytes(), ".rela.dyn")) == (1 if packed else 72), path)
    run(ref, "-o", "bad", "--pack-dyn-relocs=unknown", "-shared", "-soname", "x", "table.o",
        failure="expected relr or none for --pack-dyn-relocs")


def test(ref, tools):
    assemble("table", DENSE)
    assemble("root", ROOT)
    assemble("entry", START+"\n.data\n.balign 8\n.quad label\nlabel: .quad 0")
    compile_c("gcc", "dep.o", "long value = 40; int plus(int x) {return x+2;}")
    link(ref, "dep.so", ["-shared", "-soname", "dep.so", versioned("V1"), "dep.o"])
    for name, tool in tools:
        pointers(ref, name, tool)
        for mode in ["lazy", "now"]:
            mixed(ref, name, tool, mode)
    local_got(ref)
    glibc(ref)
    options(ref)


def main():
    if len(sys.argv) == 4 and sys.argv[1] == "--observe":
        observe(Path(sys.argv[2]), True, sys.argv[3] == "now")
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
    print("Lean RELR tables, addends, odd-site fallback, callback arrays and glibc capability passed")


if __name__ == "__main__":
    main()
