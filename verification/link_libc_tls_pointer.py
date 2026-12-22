"""Throw pointers into another DSO's TLS and check versioned catch slots."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import tempfile

from link_dynamic import sections
from link_dynamic_objects import link
from link_dynamic_tls_compare import evidence
from link_dynamic_tls_indirect import build
from link_libc import ARGS
from link_libc_interop import execute
from link_reference_tools import assemble, rela_entries, require, run


PROVIDER = """
#include <uchar.h>
__thread char16_t marker = 19;
void *owner(void) { return &marker; }
"""
ACCESS = """
#include <uchar.h>
extern __thread char16_t marker;
void *MODEL(void) { return &marker; }
"""
COMMON = """
extern "C" {
extern __thread char16_t marker;
void *owner(), *gd(), *desc();
void fire(bool);
}
"""
THROW = """
struct Guard { ~Guard() { ++marker; } };
extern "C" void fire(bool empty) {
    Guard cleanup;
    if (empty) throw nullptr;
    throw &marker;
}
"""
SELECT = """
.text
.globl select_type
.type select_type,@function
select_type:
.cfi_startproc
    testl %edi,%edi
    cmoveq _ZTIPDs@GOTPCREL(%rip),%r8
    cmovneq _ZTIDn@GOTPCREL(%rip),%r8
    movq %r8,%rax
    ret
.cfi_endproc
.size select_type,.-select_type
"""
CATCH = """
#include <pthread.h>
#include <typeinfo>
extern "C" const void *select_type(int);
static bool exercise() {
    if (marker != 19 || &marker != gd() || &marker != desc() || &marker != owner())
        return false;
    try { fire(false); return false; }
    catch (const char16_t* p) {
        if (p != &marker || p != desc() || *p != 20) return false;
    } catch (...) { return false; }
    try { fire(true); return false; }
    catch (const char16_t* p) { return !p && marker == 21 && gd() == &marker; }
    catch (...) { return false; }
}
static void *worker(void *other) {
    return other != &marker && exercise() ? other : nullptr;
}
int main() {
    if (select_type(0) != &typeid(char16_t*) || select_type(1) != &typeid(nullptr))
        return 4;
    pthread_t thread;
    void *result;
    if (pthread_create(&thread, nullptr, worker, &marker)) return 1;
    bool ok = exercise();
    if (pthread_join(thread, &result)) return 2;
    return ok && result == &marker && marker == 21 ? 42 : 3;
}
"""


def inspect(ref, out, options):
    image = out.read_bytes()
    syms, rows = evidence(image)
    require(all((b"marker", k) in rows for k in [16, 17, 18, 36]), "missing TLS lookup")
    rels = run("readelf", "-Wr", out)
    for label in ["_ZTIPDs@CXXABI_1.3.3", "_ZTIPKDs@CXXABI_1.3.3", "_ZTIDn@CXXABI_1.3.5"]:
        require(label in rels, label)
    # Preserve the incoming field but pick the unqualified pointer's
    # descriptor instead of the pointer-to-const catch type.
    field, slot = rows[b"_ZTIPKDs", 1]
    changed = bytearray(image)
    struct.pack_into("<I", changed, field+12, syms[b"_ZTIPDs"][0])
    Path("bad").write_bytes(changed)
    run(ref, "--compare-unwind", "bad", *options, failure="uncaught exception")
    # Even the second word written by the TLS resolver must stay
    # clear of the loaded handler pointer.
    changed = bytearray(image)
    struct.pack_into("<Q", changed, rows[b"marker", 36][0], slot-8)
    Path("bad").write_bytes(changed)
    run(ref, "--check", "bad", *options, failure="uncaught exception")


def conditional(ref, out, opts):
    data = Path("select.o").read_bytes()
    sec = sections(data)
    first, second = rela_entries(data, sec, ".rela.text")
    require(first[2] == second[2] == 9, (first, second))
    p, off = first[:2]
    text = sec[".text"][0]+off
    for at, value in [(text-4, 0x44), (text-3, 0x0e), (text-2, 0x46), (text-1, 4),
                      (p+8, 42), (p+16, 0xfa)]:
        changed = bytearray(data)
        changed[at] = value
        Path("broken.o").write_bytes(changed)
        bad = ["broken.o" if f == "select.o" else f for f in opts]
        run(ref, "-o", "invalid", *bad, failure="uncaught exception")
        require(not Path("invalid").exists(), "published malformed conditional move")

    image = out.read_bytes()
    start, size = sections(image)[".text"]
    code = image[start:start+size]
    q = start+code.index(bytes.fromhex("4c 0f 44 05"))+4
    require(image[q+4:q+8] == bytes.fromhex("4c 0f 45 05"), "missing CMOVNE")
    # Both instructions are valid. Change the condition, destination
    # register or target while preserving a well-formed instruction.
    for i in [q-4, q-2, q-1, q]:
        bad = bytearray(image)
        if i == q:
            delta, = struct.unpack_from("<i", image, q+8)
            struct.pack_into("<i", bad, q, delta+8)
        else:
            bad[i] ^= {q-4: 4, q-2: 1, q-1: 8}[i]
        Path("bad").write_bytes(bad)
        run(ref, "--compare-unwind", "bad", *opts, failure="uncaught exception")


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
        build("gcc", "provider.o", [], PROVIDER)
        link(ref, "marker.so", ["-shared", "-soname", "marker.so", "provider.o"])
        build("gcc", "gd.o", ["-fno-plt"], ACCESS.replace("MODEL", "gd"))
        build("gcc", "desc.o", ["-mtls-dialect=gnu2"], ACCESS.replace("MODEL", "desc"))
        assemble("select", SELECT)
        for i, (a, b) in enumerate([("g++", args.clang), (args.clang, "g++")]):
            for compiler, source, obj in [(a, THROW, "throw.o"), (b, CATCH, "catch.o")]:
                run(compiler, "-std=c++17", "-O2", "-fPIE", "-ffunction-sections", "-fdata-sections",
                    "-x", "c++", "-c", "-", "-o", obj, source=COMMON+source)
            files = ["catch.o", "throw.o", "select.o", "gd.o", "desc.o", "marker.so"]
            opts = ["-z", "relro", "-rpath", "$ORIGIN", *ARGS, *files]
            out = Path(f"pointer-{i}")
            link(ref, out, opts)
            execute(out)
            inspect(ref, out, opts)
            if not i:
                conditional(ref, out, opts)
            packed = out.with_suffix(".packed")
            link(ref, packed, ["-z", "now", "-z", "pack-relative-relocs", *opts])
            execute(packed)
            for driver in ["-fuse-ld=bfd"] + (["-B./bin/"] if bald else []):
                run("g++", driver, "-pie", "-pthread", "-Wl,-rpath,$ORIGIN", "-o", "other", *files)
                execute(Path("other"))
                run(ref, "--compare-tls", "other", *opts)
                run(ref, "--compare-unwind", "other", *opts)
    print("Checked thread-specific pointer and null catches through three imported TLS access models")


if __name__ == "__main__":
    main()
