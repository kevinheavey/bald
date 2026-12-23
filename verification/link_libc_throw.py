"""Check shared RTTI identities from direct throws across GCC and Clang frames."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import subprocess
import tempfile

from link_dynamic import sections
from link_dynamic_objects import link
from link_reference_tools import (
    assemble, at, compare_file, compare_linked, hosted, linked_by, linker_arguments, refuse_copies, refuse_flips,
    rela_entries, require, run, symbol_name, symbols,
)


THROW = """
__thread volatile int cleaned = 30;
struct Guard { ~Guard() { cleaned += 3; } };
int raise_test(int n) {
    Guard guard;
    if (n == 2) throw 11;
    if (n == 3) throw 9L;
    if (n == 4) throw 'a';
    return 24;
}
"""

CATCH = """
extern __thread volatile int cleaned;
int raise_test(int);
int main(int argc, char**) {
    try {
        int v = raise_test(argc);
        return cleaned + v;
    } catch (int i) {
        return cleaned + i;
    } catch (long l) {
        return cleaned + l;
    } catch (...) {
        return cleaned + 21;
    }
}
"""

LENGTH = """
#include <stdexcept>
__attribute__((noinline)) int helper() { std::__throw_length_error("length"); }
int main() {
    try { return helper(); }
    catch (const std::length_error&) { return 41; }
    catch (const std::exception&) { return 9; }
}
"""


def execute(path, expected):
    for env in [{}, {"LD_BIND_NOW": "1"}, {"LD_BIND_NOT": "1"}]:
        for i, status in enumerate(expected):
            p = subprocess.run([path.resolve(), *(["arg"]*i)], env=env,
                               capture_output=True, timeout=10)
            require((p.returncode, p.stdout, p.stderr) == (status, b"", b""), (path, env, p))


def compare(ref, bald, path, args, inputs, expected):
    link(ref, path, args)
    execute(path, expected)
    for option in ["-fuse-ld=bfd"] + (["-B./bin/"] if bald else []):
        run("g++", "-pie", option, "-o", "other", *inputs)
        execute(Path("other"), expected)
        compare_linked(ref, "other")


def changed_input(ref, path, data, *args):
    """Check that the bad.o in `args` with this data does not link, or that it makes another file than `path`,
    which has the same command with the good object."""
    Path("bad.o").write_bytes(data)
    Path("bad").unlink(missing_ok=True)
    p = subprocess.run([ref, "-o", "bad", *args], capture_output=True, text=True, timeout=60)
    if p.returncode == 0:
        compare_file(ref, "bad", *args)
        compare_file(ref, path, *args, failure="link-reference: ")
    else:
        require(p.returncode == 1 and p.stderr.startswith("link-reference: "), (args, p))
        require(not Path("bad").exists(), "published a rejected input")


def refuse_changes(ref, path, good, copies):
    """Check that the comparison refuses every changed copy of a file, with the command that linked it."""
    args = [str(a) for a in linker_arguments(linked_by(path)[1])]
    i = args.index("-o")
    refuse_copies(Path(ref).with_name("LinkReferenceCompare"), path, good, copies, args[:i]+args[i+2:])


def unread_table(ref, data, *args):
    """Check that the bad.o in `args` with this data does not link, or that unwinding does not trust one of its
    exception tables. A linker copies the bytes of a table that means nothing."""
    Path("bad.o").write_bytes(data)
    Path("bad").unlink(missing_ok=True)
    p = subprocess.run([ref, "-o", "bad", *args], capture_output=True, text=True, timeout=60)
    if p.returncode == 0:
        tool = Path(ref).with_name("SystemLinkUnwindMain")
        p = subprocess.run([tool, "bad", *args], capture_output=True, text=True, timeout=60)
        if p.returncode == 0:
            require("Did not read" in p.stdout, (args, p))
            return
    else:
        require(not Path("bad").exists(), "published a rejected input")
    require(p.returncode == 1 and p.stderr.startswith("link-reference: "), (args, p))


def inspect(ref, path, args, copied=False):
    data = path.read_bytes()
    sec = sections(data)
    text = run("readelf", "-Wr", path)
    for name in ["__cxa_throw", "__cxa_allocate_exception", "__gxx_personality_v0"]:
        require(name+"@CXXABI_1.3 " in text, name)
    slots = {}
    flips = []
    for p, site, kind, idx, addend in rela_entries(data, sec, ".rela.dyn"):
        name = symbol_name(data, sec, idx, True)
        if not name.startswith(b"_ZTI"):
            continue
        require(addend == 0 and name.decode()+"@CXXABI_1.3 " in text, name)
        entries = slots.setdefault(name, {})
        require(kind not in entries, ("duplicate RTTI slot", name))
        entries[kind] = (idx, site)
        flips.append(p+12)
    # Catches read pointers in data. Throws load the type from the GOT, or take the address of its copy.
    require({name: set(entries) for name, entries in slots.items()} == (
        {b"_ZTIi": {1, 5, 6}, b"_ZTIl": {1, 5}, b"_ZTIc": {5}} if copied else
        {b"_ZTIi": {1, 6}, b"_ZTIl": {1, 6}, b"_ZTIc": {6}}), slots)
    table, size = sec[".gcc_except_table"]
    for name in [b"_ZTIi", b"_ZTIl"]:
        entries = slots[name]
        idx, handler = entries[1]
        throw, site = entries[5 if copied else 6]
        require(idx == throw and handler != site, ("inconsistent throw and catch", name))
        require(any(p+struct.unpack_from("<i", data, p)[0] == handler
                    for p in range(table, table+size-3, 4)), "unreferenced type slot")
        flips.append(sec[".gnu.version"][0]+2*idx)
    refuse_flips(ref, path, args, flips)


def malformed(ref):
    data = Path("clang-catch.o").read_bytes()
    sec = sections(data)
    pointers = list(rela_entries(data, sec, ".rela.data"))
    fields = list(rela_entries(data, sec, ".rela.gcc_except_table.main"))
    require(sorted(row[1] for row in pointers) == sorted(row[4] for row in fields) == [0, 8],
            "expected two LLVM type pointers in one section")
    link(ref, "types", hosted("clang-catch.o", "gcc-throw.o"))
    for p in [row[0]+i for row in pointers+fields for i in [0, 8, 16]]:
        changed = bytearray(data)
        changed[p] ^= 1
        changed_input(ref, "types", changed, *hosted("bad.o", "gcc-throw.o"))


ADDRESS = """
.text
.globl same_address
.type same_address,@function
same_address:
    leaq _ZTIi(%rip), %r9
    movq _ZTIi@GOTPCREL(%rip), %rax
    cmpq %r9, %rax
    sete %al
    movzbl %al, %eax
    ret
.size same_address,.-same_address
"""


def gcc_pie(ref, bald):
    # GCC normally passes the type via a PC32 LEA, which needs a copy in the program. Add a second
    # reference in a high register and compare to an ordinary GOT load.
    driver = 'extern "C" int same_address();\n' + CATCH.replace(
        "try {", "if (!same_address()) return 1; try {")
    for name, code in [("from", THROW), ("to", driver)]:
        run("g++", "-std=c++17", "-O2", "-fPIE", "-ffunction-sections", "-x", "c++",
            "-c", "-", "-o", name+".o", source=code)
    inputs = ["from.o", assemble("address", ADDRESS), "to.o"]
    path = Path("gcc-pie")
    args = hosted(*inputs)
    compare(ref, bald, path, args, inputs, [57, 44, 42, 54])
    inspect(ref, path, args, True)
    data = path.read_bytes()
    sec = sections(data)
    entry = symbols(path)["same_address"][0]
    pos = at(data, entry)
    require(data[pos:pos+3] == bytes([0x4c, 0x8d, 0x0d]), "lost register bits")
    require(data[pos+7:pos+10] == bytes([0x48, 0x8b, 5]), "expected a GOT load")
    slots = {kind: site for _, site, kind, idx, _ in rela_entries(data, sec, ".rela.dyn")
             if symbol_name(data, sec, idx, True) == b"_ZTIi"}
    for p, kind in [(0, 5), (7, 6)]:
        require(entry+p+7+struct.unpack_from("<i", data, pos+p+3)[0] == slots[kind], "wrong copy or GOT slot")
    refuse_flips(ref, path, args, [p+i for p in [pos, pos+7] for i in range(4)])
    original = Path("address.o").read_bytes()
    table = sections(original)
    code, row = table[".text"][0], table[".rela.text"][0]
    for p in [code, code+1, code+2, row, row+8, row+16]:
        changed = bytearray(original)
        changed[p] ^= 1
        changed_input(ref, path, changed, *hosted("from.o", "bad.o", "to.o"))


def programs(ref, bald, clang):
    for label, compiler in [("gcc", "g++"), ("clang", clang)]:
        for action, code in [("throw", THROW), ("catch", CATCH)]:
            run(compiler, "-std=c++17", "-O2", "-fPIC", "-ftls-model=initial-exec",
                "-ffunction-sections", "-fdata-sections", "-x", "c++", "-c", "-",
                "-o", label+"-"+action+".o", source=code)
    malformed(ref)
    gcc_pie(ref, bald)
    for a in ["gcc", "clang"]:
        for b in ["gcc", "clang"]:
            path = Path(a+"-"+b)
            inputs = [a+"-throw.o", b+"-catch.o"]
            if a == "clang":
                inputs.reverse()
            args = hosted("-z", "now" if b == "gcc" else "lazy", *inputs)
            compare(ref, bald, path, args, inputs, [57, 44, 42, 54])
            inspect(ref, path, args)
    run("g++", "-O2", "-fPIE", "-x", "c++", "-c", "-", "-o", "length.o", source=LENGTH)
    compare(ref, bald, Path("length"), hosted("length.o"), ["length.o"], [41])
    require("_ZTISt12length_error@GLIBCXX_3.4 " in run("readelf", "-Wr", "length"),
            "standard exception version")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--clang", default="clang")
    args = parser.parse_args()
    ref = args.ref.resolve()
    bald = args.bald.resolve() if args.bald else None
    with tempfile.TemporaryDirectory() as root, chdir(root):
        if bald:
            Path("bin").mkdir()
            Path("bin/ld").symlink_to(bald)
        programs(ref, bald, args.clang)
    print("Lean GCC and Clang exception pointers, scalar throws and catches passed")


if __name__ == "__main__":
    main()
