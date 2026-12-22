"""Check dynamic C++ TLS initialization, retry and destructor ordering in a glibc PIE."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import subprocess
import tempfile

from link_dynamic import damaged, frame_index, sections
from link_dynamic_objects import compile_c, link
from link_dynamic_relr import PACK, decode
from link_libc import ARGS
from link_reference_frame_audit import without_sections
from link_reference_tools import at, named_sections, rela_entries, require, run


HEADER = """
struct Item {
    int id;
    explicit Item(int);
    ~Item();
};
extern Item global;
int use(int);
"""

OBJECTS = """
extern "C" void emit(int) noexcept;
Item::Item(int n) : id(n) {
    if (n == '!') throw n;
}
Item::~Item() { emit(id); }
Item global('G');
"""

LOCAL = """
int use(int n) {
    thread_local Item first(n);
    thread_local Item second(n+1);
    return 10*first.id + second.id;
}
"""

PROGRAM = """
#include <pthread.h>
extern "C" void *__dso_handle;
extern "C" void *const registration;

bool exercise(int n) {
    try {
        use('!');
        return false;
    } catch (int e) {
        if (e != '!') return false;
    }
    return use(n) == 11*n+1 && use('Z') == 11*n+1;
}

void *worker(void *arg) {
    return exercise(*static_cast<int *>(arg)) ? arg : nullptr;
}

int main(int argc, char**) {
    if (__dso_handle != &__dso_handle || registration != __dso_handle) return 1;
    if (global.id != 'G' || !exercise('m')) return 2;
    for (int n = 'a'; n <= 'e'; n += 2) {
        pthread_t t;
        void *out;
        if (pthread_create(&t, nullptr, worker, &n) || pthread_join(t, &out) || out != &n) return 3;
    }
    return use('!') == 11*'m'+1 ? 42 : 4;
}
"""

SINGLE = """
#include <unistd.h>
struct Mark { ~Mark(); };
Mark::~Mark() { write(1, "t", 1); }
int main() {
    thread_local Mark tls;
    return 42;
}
"""

TRACE = """
#include <unistd.h>
extern void *__dso_handle;
void *const registration = &__dso_handle;
void emit(int n) {
    char c = n;
    write(1, &c, 1);
}
"""


def execute(path):
    # Each pair is reversed. The main thread's pair precedes the global.
    for env in [{}, {"LD_BIND_NOW": "1"}, {"LD_BIND_NOT": "1"}]:
        proc = subprocess.run([path.resolve()], capture_output=True, env=env, timeout=10)
        require((proc.returncode, proc.stdout, proc.stderr) == (42, b"badcfenmG", b""), (path, env, proc))


def inspect(ref, path, args, packed):
    data = path.read_bytes()
    sec = sections(data)
    frame_index(data, True)
    require("__dso_handle" not in run("readelf", "-W", "--dyn-syms", path), "exported handle")
    relocs = run("readelf", "-Wr", path)
    for name in ["__cxa_atexit@GLIBC_2.2.5", "__cxa_thread_atexit@CXXABI_1.3.7"]:
        require(name+" " in relocs, ("missing destructor registration", name))
    start, size = sec[".data.rel.ro"]
    require(size == 16, ("expected registration and handle", size))
    handle = start+8
    words = {site: struct.unpack_from("<Q", data, at(data, site))[0]
             for site in decode(path, packed)}
    for p, site, kind, sym, addend in rela_entries(data, sec, ".rela.dyn"):
        if kind == 8:
            require(sym == 0 and site not in words, "duplicate or symbolic relative pointer")
            words[site] = addend
            if site == handle:
                damaged(ref, path, args, ".rela.dyn", p-sec[".rela.dyn"][0]+16, "uncaught exception")
    require(words.get(start) == words.get(handle) == handle, ("inconsistent DSO handle", words))
    if packed:
        damaged(ref, path, args, ".data.rel.ro", 8, "uncaught exception")
    text, length = sec[".text"]
    # LEA into the third argument register of __cxa_{thread_,}atexit.
    sites = [p for p in range(text+3, text+length-3) if data[p-3:p] == b"\x48\x8d\x15" and
             p+4+struct.unpack_from("<i", data, p)[0] == handle]
    require(len(sites) >= 3, ("missing handle arguments", sites))
    damaged(ref, path, args, ".text", sites[0]-text, "uncaught exception")


def compare(ref, args, clang):
    run(ref, "--compare-unwind", "other", *args)
    data = Path("other").read_bytes()
    sec = sections(data)
    rows = [(p, site, addend) for p, site, kind, _, addend in
            rela_entries(data, sec, ".rela.dyn") if kind == 8]
    [handle] = [site for _, site, target in rows if site == target]
    pointers = [p for p, _, target in rows if target == handle]
    require(len(pointers) >= 2, "missing self-pointer or registration")

    def reject(p, message="uncaught exception"):
        bad = bytearray(data)
        bad[p] ^= 8
        Path("changed").write_bytes(bad)
        run(ref, "--compare-unwind", "changed", *args, failure=message)

    # The handle, registration variable and any remaining GOT copy.
    for p in pointers:
        reject(p+16)
    [h] = named_sections(data, ".text")
    addr, start, size = struct.unpack_from("<QQQ", data, h+16)
    sites = [(p, data[p-1]) for p in range(start+3, start+size-3)
             if data[p-3:p-1] == b"\x48\x8d" and
             addr+p-start+4+struct.unpack_from("<i", data, p)[0] == handle]
    require(any(reg == 0x15 for _, reg in sites), "missing registration argument")
    if clang:
        require(any(reg == 5 for _, reg in sites), "missing relaxed handle load")
    for p, reg in sites:
        if reg == 0x15:
            reject(p, "different runtime destructor handle")
        else:
            reject(p)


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
        compile_c("gcc", "trace.o", TRACE)
        for key, tool in [("gcc", "g++"), ("clang", args.clang)]:
            for part, src in [("objects", OBJECTS), ("local", LOCAL), ("main", PROGRAM)]:
                run(tool, "-std=c++17", "-O2", "-ffunction-sections", "-fdata-sections", "-fPIE",
                    "-x", "c++", "-c", "-o", f"{key}-{part}.o", "-", source=HEADER+src)
        for i, files in enumerate([["gcc-local.o", "clang-objects.o", "gcc-main.o", "trace.o"],
                                   ["trace.o", "clang-main.o", "gcc-objects.o", "clang-local.o"]]):
            path = Path(f"life-{i}")
            options = [*(PACK if i else []), "-z", ["lazy", "now"][i], "-z", "relro", *ARGS, *files]
            link(ref, path, options)
            inspect(ref, path, options, bool(i))
            execute(path)
            for option in ["-fuse-ld=bfd"] + (["-B./bin/"] if bald else []):
                run("g++", "-pie", option, "-o", "other", *files)
                execute(Path("other"))
                compare(ref, options, i == 1)
        # With no exceptions or other relro data, create the storage
        # on demand and still pull in the C++ thread exit routine.
        for i, tool in enumerate(["g++", args.clang]):
            run(tool, "-std=c++17", "-O2", "-fPIE", "-fno-exceptions", "-x", "c++",
                "-c", "-o", "only.o", "-", source=SINGLE)
            path = Path(f"only-{i}")
            link(ref, path, [*ARGS, "only.o"])
            require(sections(path.read_bytes())[".data.rel.ro"][1] == 8, "bad handle size")
            proc = subprocess.run([path.resolve()], capture_output=True, timeout=10)
            require((proc.returncode, proc.stdout, proc.stderr) == (42, b"t", b""), (tool, proc))
            for driver in ["-fuse-ld=bfd"] + (["-B./bin/"] if bald else []):
                run("g++", driver, "-pie", "-Wl,--hash-style=both", "only.o", "-o", "native")
                data = without_sections(Path("native").read_bytes())
                Path("stripped").write_bytes(data)
                run(ref, "--compare-unwind", "stripped", *ARGS, "only.o")
                bad = bytearray(data)
                image = Path("native").read_bytes()
                [slot] = [p+16 for p, site, kind, _, addend in
                          rela_entries(image, sections(image), ".rela.dyn")
                          if kind == 8 and site == addend]
                # The CRT finalizer reads this self-pointer before the
                # comparison reaches the application's registration sites.
                bad[slot] ^= 8
                Path("stripped").write_bytes(bad)
                run(ref, "--compare-unwind", "stripped", *ARGS, "only.o",
                    failure="different startup callbacks")
        compile_c("gcc", "conflict.o", "void *__dso_handle;")
        run(ref, "-o", "bad", *options, "conflict.o", failure="invalid __dso_handle declaration")
    print("C++ TLS retry, pthread and process destruction order, RELA and RELR handles passed")


if __name__ == "__main__":
    main()
