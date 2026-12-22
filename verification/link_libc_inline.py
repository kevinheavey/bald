"""Check COMDAT elimination for C++ inline code, its LSDA and its ordinary and exception FDEs."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import subprocess
import tempfile

from link_dynamic import damaged, frame_index, sections
from link_dynamic_objects import link
from link_libc import ARGS
from link_reference_tools import rela_entries, require, run, symbol_name, symbol_table_header


INLINE = """
extern void report(int);
struct A {
    int a;
    ~A() { report(a); }
};

__attribute__((noinline)) inline int f(int n) {
    A v{2};
    if (n == 9) throw n;
    return n;
}

int ENTRY(int n) {
    thread_local A var{n};
    return f(var.a);
}
"""

MAIN = """
#include <exception>
#include <cstdlib>
#include <unistd.h>
int use(int), alt(int);
static bool fail;
void report(int n) {
    if (fail) throw n;
    char c = n+'0';
    write(1, &c, 1);
}
static void stop() { std::_Exit(61); }

int main(int argc, char**) {
    std::set_terminate(stop);
    fail = argc > 2;
    try {
        if (use(3) != 3 || use(8) != 3) return 1;
        return alt(argc == 1 ? 9 : 4) + 32;
    } catch (int a) {
        return a+33;
    }
}
"""


def execute(path):
    # First unwind through f, then return normally. Finally throw
    # from the noexcept destructor and observe std::terminate.
    for n, (status, out) in enumerate([(42, b"22293"), (36, b"22243"), (61, b"")]):
        for env in [{}, {"LD_BIND_NOW": "1"}, {"LD_BIND_NOT": "1"}]:
            proc = subprocess.run([path.resolve(), *(["x"] * n)], capture_output=True,
                                  timeout=10, env=env)
            require((proc.returncode, proc.stdout, proc.stderr) == (status, out, b""), (path, proc))


def groups(data):
    _, rows = symbol_table_header(data)
    sec = sections(data)
    for h in rows:
        if struct.unpack_from("<I", data, h+4)[0] != 17:
            continue
        off, size, _, sym = struct.unpack_from("<QQII", data, h+24)
        name = symbol_name(data, sec, sym, False)
        require(struct.unpack_from("<I", data, off)[0] == 1, "non-COMDAT group")
        yield name, off, struct.unpack_from(f"<{size//4-1}I", data, off+4)


def expected(files):
    seen = set()
    kept = []
    dropped = []
    for obj in files:
        data = Path(obj).read_bytes()
        sec = sections(data)
        _, rows = symbol_table_header(data)
        lost = set()
        for name, _, members in groups(data):
            if name in seen:
                lost.update(members)
            seen.add(name)
        eh = sec[".eh_frame"][0]
        for _, site, _, sym, _ in rela_entries(data, sec, ".rela.eh_frame"):
            idx, = struct.unpack_from("<H", data, sec[".symtab"][0]+24*sym+6)
            if not struct.unpack_from("<Q", data, rows[idx]+8)[0] & 4:
                continue
            length, aug = struct.unpack_from("<IB", data, eh+site+4)
            (dropped if idx in lost else kept).append((length, aug))
    require(any(aug == 4 for _, aug in dropped), "no duplicate exceptional function")
    if files[0].startswith("clang") and files[1].startswith("clang"):
        require(any(aug == 0 for _, aug in dropped), "no duplicate ordinary helper")
    return sorted(kept)


def inspect(ref, path, args, files):
    data = path.read_bytes()
    frame_index(data, True)
    sec = sections(data)
    hdr, size = sec[".eh_frame_hdr"]
    entries = [(hdr+pc, hdr+fde) for pc, fde in
               struct.iter_unpack("<ii", data[hdr+12:hdr+size])]
    actual = sorted(struct.unpack_from("<IB", data, p+12) for _, p in entries)
    want = expected(files)
    require(actual == want, (files, actual, want))
    syms, length = sec[".dynsym"]
    names = [symbol_name(data, sec, i, True) for i in range(length//24)]
    require(names.count(b"_Z1fi") == 1 and b"__clang_call_terminate" not in names, names)
    fn, = struct.unpack_from("<Q", data, syms+24*names.index(b"_Z1fi")+8)
    fde, = [p for pc, p in entries if pc == fn]
    first = sections(Path(files[0]).read_bytes())[".text._Z1fi"][1]
    require(struct.unpack_from("<I", data, fde+12)[0] == first, "losing inline implementation")
    damaged(ref, path, args, ".eh_frame", fde-sec[".eh_frame"][0]+17, "uncaught exception")


def malformed(ref, files):
    winner, loser, main = files
    original = Path(loser).read_bytes()
    data = bytearray(original)
    _, headers = symbol_table_header(data)
    # Swap whole LSDAs between two well-formed groups. The frame
    # relocations still associate each table with the original function.
    fields = []
    for _, off, members in groups(data):
        if len(members) == 3 and struct.unpack_from("<Q", data, headers[members[-1]]+8)[0] == 0x202:
            fields.append(off+12)
    a, b = fields
    data[a:a+4], data[b:b+4] = data[b:b+4], data[a:a+4]
    Path("crossed.o").write_bytes(data)
    # Clang places the second group header after the first LSDA.
    # Its crossed group therefore fails the earlier membership check.
    reason = ("invalid group membership" if loser.startswith("clang")
              else "inconsistent COMDAT frame and exception table")
    run(ref, "-o", "bad", *ARGS, winner, "crossed.o", main, failure=reason)
    data = bytearray(original)
    sec = sections(data)
    start, size = sec[".symtab"]
    i, = [i for i in range(size//24) if symbol_name(data, sec, i, False) == b"_Z1fi"]
    data[start+i*24+4] = 0x12
    Path("strong.o").write_bytes(data)
    run(ref, "-o", "bad", *ARGS, winner, "strong.o", main, failure="invalid inline function group")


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
        for key, tool in [("gcc", "g++"), ("clang", args.clang)]:
            for part in ["use", "alt", "main"]:
                run(tool, "-std=c++17", "-O2", "-fPIE", "-ffunction-sections", "-fdata-sections",
                    "-x", "c++", "-c", "-o", f"{key}-{part}.o", "-",
                    source=MAIN if part == "main" else INLINE.replace("ENTRY", part))
        for i, (a, b) in enumerate([("gcc", "gcc"), ("clang", "clang"),
                                    ("gcc", "clang"), ("clang", "gcc")]):
            files = [f"{a}-use.o", f"{b}-alt.o", f"{a}-main.o"]
            options = ["-z", "now" if i % 2 else "lazy", "-z", "relro", *ARGS, *files]
            path = Path(f"inline-{i}")
            link(ref, path, options)
            inspect(ref, path, options, files)
            execute(path)
            for option in ["-fuse-ld=bfd"] + (["-B./bin/"] if bald else []):
                run("g++", "-pie", option, "-o", "other", *files)
                execute(Path("other"))
                run(ref, "--compare-unwind", "other", *options)
            if i < 2:
                malformed(ref, files)
    print("C++ inline functions, grouped frame elimination, destructor cleanup and termination passed")


if __name__ == "__main__":
    main()
