"""Unwind through a destructor into a handler in a Lean-linked glibc PIE."""

import argparse
from contextlib import chdir
import os
from pathlib import Path
import struct
import subprocess
import tempfile

from link_dynamic import damaged, sections
from link_libc import ARGS
from link_reference_tools import at, require, run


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

    require(data[frame+9:frame+14] == b"zPLR\0", "missing C++ augmentation")
    pointer, info, addend = struct.unpack_from("<QQq", data, sec[".rela.dyn"][0])
    require(at(data, pointer) == target(frame+19) == sec[".data"][0] and
            info % 2**32 == 1 and addend == 0, "wrong indirect personality")
    require(sec[".eh_frame_hdr"][1] == 28, "expected two indexed functions")
    changes = [(".eh_frame", 18), (".eh_frame", 19), (".gcc_except_table", 0),
               (".gcc_except_table", length-1), (".data", 0), (".rela.dyn", 0),
               (".rela.dyn", 8), (".rela.dyn", 12), (".rela.dyn", 16),
               (".gnu.version", 2*(info >> 32)), (".eh_frame_hdr", 24)]
    pos = frame+32
    targets = []
    for _ in range(2):
        require(data[pos+16] == 4, "missing LSDA pointer")
        targets.append(target(pos+17))
        for delta in [4, 8, 12, 16, 17, 21]:
            changes.append((".eh_frame", pos-frame+delta))
        pos += 4 + struct.unpack_from("<I", data, pos)[0]
    require(pos == frame+size-4 and len(set(targets)) == 2 and
            all(table <= i < table+length for i in targets), "invalid exception table extents")
    require({data[i:i+2] for i in targets} == {b"\xff\xff", b"\xff\x9b"}, "wrong handlers")
    for label, offset in changes:
        damaged(ref, path, [*ARGS, obj], label, offset, "uncaught exception")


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
        (".rela"+PERSONALITY, 16, 1), (PERSONALITY, 0, 1), (".group", 0, 0),
        (".gcc_except_table", 0, 0), (".gcc_except_table", 2, 4),
        (".gcc_except_table", 3, 0x7f), (".gcc_except_table", 6, 0x7f),
        (".gcc_except_table", 7, 1), (".gcc_except_table", length-1, 1),
    ]:
        off, size = sec[name]
        require(offset < size and data[off+offset] != value, (name, offset))
        changed = bytearray(data)
        changed[off+offset] = value
        Path("bad.o").write_bytes(changed)
        run(ref, "-o", "bad", *ARGS, "bad.o", failure="uncaught exception")
        require(not Path("bad").exists(), "published invalid C++ image")
    # A well-formed class reference can still lack a supported import.
    typed = SOURCE.replace("catch (...)", "catch (const std::bad_array_new_length&)")
    run("g++", *FLAGS, "-O1", "-c", "-x", "c++", "-", "-o", "typed.o", source=typed)
    require("_ZTISt20bad_array_new_length" in run("nm", "-u", "typed.o").split(), "missing RTTI")
    run(ref, "-o", "bad", *ARGS, "typed.o", failure="invalid exception reference")
    require(not Path("bad").exists(), "published unresolved class handler")

    # Keep the indirection and its target consistent while replacing
    # the supported const int* with an invalid pointee encoding.
    typed = SOURCE.replace("catch (...)", "catch (const int*)")
    run("g++", *FLAGS, "-O1", "-c", "-x", "c++", "-", "-o", "typed.o", source=typed)
    require("_ZTIPKi" in run("nm", "-u", "typed.o").split(), "missing pointer RTTI")
    run(ref, "-o", "pointer", *ARGS, "typed.o")
    run(ref, "--check", "pointer", *ARGS, "typed.o")
    data = Path("typed.o").read_bytes()
    Path("bad.o").write_bytes(data.replace(b"_ZTIPKi", b"_ZTIPKz"))
    run(ref, "-o", "bad", *ARGS, "bad.o", failure="unsupported C++ type")
    require(not Path("bad").exists(), "published invalid pointer handler")


def replay(ref, bald, name, flags, source, call):
    obj = Path(name+".o")
    run("g++", *FLAGS, *flags, "-c", "-x", "c++", "-", "-o", obj, source=source)
    out = Path(name)
    run(ref, "-o", out, *ARGS, obj)
    run(ref, "--check", out, *ARGS, obj)
    execute(out)
    inspect(ref, obj, out, call)
    eager = Path(name+"-eager")
    run(ref, "-o", eager, "-z", "now", *ARGS, obj)
    run(ref, "--check", eager, "-z", "now", *ARGS, obj)
    execute(eager)
    for linker, extra in [("gnu", ["-fuse-ld=bfd"])] + ([("bald", ["-B./bin/"])] if bald else []):
        other = Path(name+"-"+linker)
        run("g++", *extra, "-pie", "-o", other, obj)
        execute(other)
        run(ref, "--compare-unwind", other, *ARGS, obj)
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
