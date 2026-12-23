"""Check shared RTTI identities from direct throws across GCC and Clang frames."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import subprocess
import tempfile

from link_dynamic import damaged, frame_index, sections
from link_dynamic_objects import link
from link_libc import ARGS
from link_reference_tools import assemble, at, compare_linked, rela_entries, require, run, symbol_name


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


def inspect(ref, path, args):
    data = path.read_bytes()
    sec = sections(data)
    frame_index(data, False)
    text = run("readelf", "-Wr", path)
    for name in ["__cxa_throw", "__cxa_allocate_exception", "__gxx_personality_v0"]:
        require(name+"@CXXABI_1.3 " in text, name)
    slots = {}
    for p, site, kind, idx, addend in rela_entries(data, sec, ".rela.dyn"):
        name = symbol_name(data, sec, idx, True)
        if not name.startswith(b"_ZTI"):
            continue
        require(kind in [1, 6] and addend == 0 and name.decode()+"@CXXABI_1.3 " in text, name)
        entries = slots.setdefault(name, {})
        require(kind not in entries, ("duplicate RTTI slot", name))
        entries[kind] = (idx, site)
        require(at(data, site) == site, "unmapped slot")
        damaged(ref, path, args, ".rela.dyn", p-sec[".rela.dyn"][0]+12, "uncaught exception")
    require(set(slots) == {b"_ZTIi", b"_ZTIl", b"_ZTIc"} and set(slots[b"_ZTIc"]) == {6}, slots)
    table, size = sec[".gcc_except_table"]
    for name in [b"_ZTIi", b"_ZTIl"]:
        entries = slots[name]
        idx, handler = entries[1]
        throw, got = entries[6]
        require(idx == throw and handler != got, ("inconsistent throw and catch", name))
        require(any(p+struct.unpack_from("<i", data, p)[0] == handler
                    for p in range(table, table+size-3, 4)), "unreferenced type slot")
        damaged(ref, path, args, ".gnu.version", 2*idx, "uncaught exception")


def malformed(ref):
    data = Path("clang-catch.o").read_bytes()
    sec = sections(data)
    pointers = list(rela_entries(data, sec, ".rela.data"))
    fields = list(rela_entries(data, sec, ".rela.gcc_except_table.main"))
    require(sorted(row[1] for row in pointers) == sorted(row[4] for row in fields) == [0, 8],
            "expected two LLVM type pointers in one section")
    for p in [sec[".data"][0], sec[".data"][0]+8] + [
            row[0]+i for row in pointers+fields for i in [0, 8, 16]]:
        changed = bytearray(data)
        changed[p] ^= 1
        Path("bad.o").write_bytes(changed)
        run(ref, "-o", "bad", *ARGS, "bad.o", "gcc-throw.o", failure="uncaught exception")
        require(not Path("bad").exists(), "published invalid type slot")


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
    # GCC normally passes the type via a PC32 LEA. Add a second
    # reference in a high register and compare to an ordinary GOT load.
    driver = 'extern "C" int same_address();\n' + CATCH.replace(
        "try {", "if (!same_address()) return 1; try {")
    for name, code in [("from", THROW), ("to", driver)]:
        run("g++", "-std=c++17", "-O2", "-fPIE", "-ffunction-sections", "-x", "c++",
            "-c", "-", "-o", name+".o", source=code)
    inputs = ["from.o", assemble("address", ADDRESS), "to.o"]
    path = Path("gcc-pie")
    args = [*ARGS, *inputs]
    compare(ref, bald, path, args, inputs, [57, 44, 42, 54])
    inspect(ref, path, args)
    data = path.read_bytes()
    sec = sections(data)
    start, size = sec[".text"]
    pos = data.index(bytes([0x4c, 0x8b, 0x0d]), start, start+size)
    require(data[pos+7:pos+10] == bytes([0x48, 0x8b, 5]), "lost register bits")
    slot, = [site for _, site, kind, idx, _ in rela_entries(data, sec, ".rela.dyn")
             if kind == 6 and symbol_name(data, sec, idx, True) == b"_ZTIi"]
    for p in [pos, pos+7]:
        require(p+7+struct.unpack_from("<i", data, p+3)[0] == slot, "GOT slot mismatch")
        for i in [0, 1, 2, 3]:
            damaged(ref, path, args, ".text", p-start+i, "uncaught exception")
    original = Path("address.o").read_bytes()
    table = sections(original)
    code, row = table[".text"][0], table[".rela.text"][0]
    for p in [code, code+1, code+2, code+3, row, row+8, row+16]:
        changed = bytearray(original)
        changed[p] ^= 1
        Path("bad.o").write_bytes(changed)
        run(ref, "-o", "bad", *ARGS, "from.o", "bad.o", "to.o", failure="uncaught exception")
        require(not Path("bad").exists(), "published invalid LEA")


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
            args = ["-z", "now" if b == "gcc" else "lazy", *ARGS, *inputs]
            compare(ref, bald, path, args, inputs, [57, 44, 42, 54])
            inspect(ref, path, args)
    run("g++", "-O2", "-fPIE", "-x", "c++", "-c", "-", "-o", "length.o", source=LENGTH)
    compare(ref, bald, Path("length"), [*ARGS, "length.o"], ["length.o"], [41])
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
