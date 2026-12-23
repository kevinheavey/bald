"""Unwind through a destructor into a handler in a Lean-linked glibc PIE."""

import argparse
from contextlib import chdir
import os
from pathlib import Path
import struct
import subprocess
import tempfile

from link_dynamic import frame_index, sections
from link_libc_throw import changed_input
from link_reference_tools import (
    at, compare_file, compare_linked, hosted, refuse_flips, rela_entries, require, run, symbol_name,
)


SOURCE = """
#include <vector>
#include <stdexcept>

static thread_local volatile int cleaned = 41;
struct Cleanup {
    ~Cleanup() { cleaned = cleaned + 1; }
};

__attribute__((noinline)) static int get(const std::vector<int>& v, int i) {
    Cleanup cleanup;
    if (i == 1) return 15;
    return v.at(i);
}

int main(int argc, char**) {
    std::vector<int> xs;
    try {
        int result = get(xs, argc);
        return result + cleaned;
    } catch (...) {
        return cleaned;
    }
}
"""

FLAGS = ["-std=c++17", "-fPIE", "-fcf-protection=none", "-fno-reorder-blocks-and-partition"]
PERSONALITY = ".data.rel.local.DW.ref.__gxx_personality_v0"


def execute(path):
    for mode in [None, "LD_BIND_NOW", "LD_BIND_NOT"]:
        env = os.environ.copy()
        for key in ["LD_BIND_NOW", "LD_BIND_NOT"]:
            env.pop(key, None)
        if mode:
            env[mode] = "1"
        for args, value in [([], 57), (["throw"], 42)]:
            p = subprocess.run([path.resolve(), *args], capture_output=True, timeout=10, env=env)
            require((p.returncode, p.stdout, p.stderr) == (value, b"", b""), (path, args, mode, p))


def inspect(ref, obj, path, call):
    data = path.read_bytes()
    sec = sections(data)
    relocs = run("readelf", "-Wr", path)
    for sym in [call, "__gxx_personality_v0@CXXABI_1.3", "__cxa_begin_catch@CXXABI_1.3",
                "__cxa_end_catch@CXXABI_1.3", "_Unwind_Resume@GCC_3.0"]:
        require(sym in relocs, sym)
    frame, size = sec[".eh_frame"]
    table, length = sec[".gcc_except_table"]

    def target(pos):
        return at(data, pos + struct.unpack_from("<i", data, pos)[0])

    # The compiler's startup files have an ordinary frame before those of the object.
    cie = frame+frame_index(data, True)
    [(row, pointer, idx)] = [(p, site, idx) for p, site, kind, idx, _ in rela_entries(data, sec, ".rela.dyn")
                             if kind == 1 and symbol_name(data, sec, idx, True) == b"__gxx_personality_v0"]
    require(at(data, pointer) == target(cie+19), "wrong indirect personality")
    header, n = sec[".eh_frame_hdr"]
    changes = [cie+18, cie+19, table, table+length-1, row, row+8, row+12, row+16,
               sec[".gnu.version"][0]+2*idx, header+n-4]
    pos = cie+32
    targets = []
    while pos < frame+size-4:
        require(data[pos+16] == 4, "missing LSDA pointer")
        targets.append(target(pos+17))
        changes.extend(pos+delta for delta in [4, 8, 12, 16, 17, 21])
        pos += 4 + struct.unpack_from("<I", data, pos)[0]
    require(len(targets) == len(set(targets)) == 2 and all(table <= i < table+length for i in targets),
            "invalid exception table extents")
    require({data[i:i+2] for i in targets} == {b"\xff\xff", b"\xff\x9b"}, "wrong handlers")
    refuse_flips(ref, path, hosted(obj), changes)


def invalid(ref, obj):
    data = obj.read_bytes()
    sec = sections(data)
    lsda, length = sec[".gcc_except_table"]
    require(data[lsda:lsda+3] == b"\xff\xff\x01", "missing cleanup")
    # The first ULEB128 call site is short in this fixture. Corrupt the
    # landing pad, then the action, then the catch-all's null type entry.
    for name, offset, value in [
        (".eh_frame", 18, 0x1b), (".eh_frame", 32+16, 0),
        (".rela.eh_frame", 8, 1), (".rela.eh_frame", 24+16, 0xff),
        (".rela.eh_frame", 48, 0xff), (".rela.eh_frame", 48+16, 0xff),
        (".rela"+PERSONALITY, 16, 1),
        (".gcc_except_table", 0, 0), (".gcc_except_table", 2, 4),
        (".gcc_except_table", 3, 0x7f), (".gcc_except_table", 6, 0x7f),
        (".gcc_except_table", 7, 1), (".gcc_except_table", length-1, 1),
    ]:
        off, size = sec[name]
        require(offset < size and data[off+offset] != value, (name, offset))
        changed = bytearray(data)
        changed[off+offset] = value
        changed_input(ref, "vector", changed, *hosted("bad.o"))
    Path("bad").unlink(missing_ok=True)
    # The type of a handler must exist, for a class and for a pointer.
    for kind, name in [("const std::bad_array_new_length&", b"_ZTISt20bad_array_new_length"),
                       ("const int*", b"_ZTIPKi")]:
        unknown = name[:-1]+b"z"
        typed = SOURCE.replace("catch (...)", f"catch ({kind})")
        run("g++", *FLAGS, "-O1", "-c", "-x", "c++", "-", "-o", "typed.o", source=typed)
        require(name.decode() in run("nm", "-u", "typed.o").split(), "missing RTTI")
        run(ref, "-o", "typed", *hosted("typed.o"))
        compare_file(ref, "typed", *hosted("typed.o"))
        Path("bad.o").write_bytes(Path("typed.o").read_bytes().replace(name, unknown))
        run(ref, "-o", "bad", *hosted("bad.o"), failure=f"undefined reference to `{unknown.decode()}'")
        require(not Path("bad").exists(), "published an unresolved handler")


def replay(ref, bald, name, flags, source, call):
    obj = Path(name+".o")
    run("g++", *FLAGS, *flags, "-c", "-x", "c++", "-", "-o", obj, source=source)
    out = Path(name)
    run(ref, "-o", out, *hosted(obj))
    compare_file(ref, out, *hosted(obj))
    execute(out)
    inspect(ref, obj, out, call)
    eager = Path(name+"-eager")
    run(ref, "-o", eager, *hosted("-z", "now", obj))
    compare_file(ref, eager, *hosted("-z", "now", obj))
    execute(eager)
    for linker, extra in [("gnu", ["-fuse-ld=bfd"])] + ([("bald", ["-B./bin/"])] if bald else []):
        other = Path(name+"-"+linker)
        run("g++", *extra, "-pie", "-o", other, obj)
        execute(other)
        compare_linked(ref, other)
    return obj


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    args = parser.parse_args()
    ref = args.ref.resolve()
    bald = args.bald.resolve() if args.bald else None
    with tempfile.TemporaryDirectory() as directory, chdir(directory):
        if bald:
            Path("bin").mkdir()
            Path("bin/ld").symlink_to(bald)
        symbol = "_ZSt24__throw_out_of_range_fmtPKcz@GLIBCXX_3.4.20"
        obj = replay(ref, bald, "vector", ["-O1"], SOURCE, symbol)
        invalid(ref, obj)
        replay(ref, bald, "split", ["-O2", "-ffunction-sections"], SOURCE, symbol)
        other = SOURCE.replace("return v.at(i);", "std::__throw_bad_alloc();")
        replay(ref, bald, "alloc", ["-O1"], other, "_ZSt17__throw_bad_allocv@GLIBCXX_3.4")
    print("Lean C++ PIEs passed cleanup, catch-all, normal return, TLS and mutation checks")


if __name__ == "__main__":
    main()
