#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Mutation fuzzer for bald's COFF/PE reader (bald-coff, bald-pe-write).

Feeds malformed COFF objects AND malformed import libraries to the release
binary and flags any run that crashes (signal), panics (Rust unwind, exit
101), or hangs. A linker must reject bad input with a clean error and never do
any of those.

Two input shapes, because they reach different parsers:

  objects (.obj)  section headers, symbol table, relocations, COMDAT
  imports (.lib)  ar member walk, the first linker member's symbol index,
                  short-import records, and the .idata synthesiser that turns
                  them into an import directory

The import arm needs llvm-dlltool to build its seed and a REAL importing
object to link against, or the import path is never entered and the .lib is
just an archive nobody reads. Both arms skip loudly when their tools are
missing rather than passing silently.

Usage:  uv run --script scripts/fuzz-coff.py [seconds] [random-seed] [--bald PATH]
"""

import os, sys, random, struct, subprocess, tempfile, time, shutil

from fuzz_support import bald_binary, check_seeds, finish_mutations, mutation_settings, run_mutation, mutate_bytes

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BALD = bald_binary(sys.argv, os.path.join(ROOT, "target", "release", "bald" + (".exe" if os.name == "nt" else "")))
WORK = tempfile.mkdtemp(prefix="bald-fuzzcoff-")

SRC = """
__declspec(dllexport) int exported_v = 3;
extern int ext_fn(int);
static int helper(int x){ return x*2+1; }
int twin_a(int x){ return x*7+3; }
int twin_b(int x){ return x*7+3; }
const char *msg = "corpus string for the merge section";
int arr[8] = {1,2,3};
__declspec(thread) int tls_v = 5;
int mainCRTStartup(void){ return helper(ext_fn(2)) + twin_a(1) + twin_b(1); }
"""


# Source that actually references imports, so linking it against the .lib
# exercises the import directory rather than ignoring the library.
IMP_SRC = """
__declspec(dllimport) void ExitProcess(unsigned);
__declspec(dllimport) int  GetStdHandle(int);
int mainCRTStartup(void){ int h = GetStdHandle(-11); ExitProcess(h); return 0; }
"""


def build_corpus():
    """Returns (seeds, companions, good_lib). `seeds` maps name -> (bytes, kind),
    `companions` an object seed's name to the object that completes its link."""
    src = os.path.join(WORK, "a.c")
    open(src, "w").write(SRC)
    # Each seed links against a companion of its own machine that defines
    # what it imports, so mutants get past symbol resolution.
    companion_src = os.path.join(WORK, "companion.c")
    open(companion_src, "w").write("int ext_fn(int x){ return x + 1; }\n")
    seeds, good = {}, {}
    for tag, target in [("x64", "x86_64-pc-windows-msvc"),
                        ("a64", "aarch64-pc-windows-msvc")]:
        o = os.path.join(WORK, f"obj_{tag}.obj")
        companion = os.path.join(WORK, f"companion_{tag}.obj")
        r = subprocess.run(["clang", f"--target={target}", "-O1", "-c", src, "-o", o],
                           capture_output=True)
        c = subprocess.run(["clang", f"--target={target}", "-O1", "-c", companion_src, "-o", companion],
                           capture_output=True)
        if r.returncode == 0 and c.returncode == 0 and os.path.exists(o):
            seeds[f"obj_{tag}.obj"] = (open(o, "rb").read(), "obj")
            good[f"obj_{tag}.obj"] = companion

    # Import-library arm: a .def -> .lib via llvm-dlltool, plus an object that
    # imports from it. Without BOTH, a mutated .lib is never actually read.
    good_lib = None
    imp_src = os.path.join(WORK, "imp.c")
    open(imp_src, "w").write(IMP_SRC)
    imp_obj = os.path.join(WORK, "imp.obj")
    d = os.path.join(WORK, "k32.def")
    open(d, "w").write("LIBRARY kernel32.dll\nEXPORTS\nExitProcess\nGetStdHandle\nWriteFile\n")
    lib = os.path.join(WORK, "k32.lib")
    ok_lib = subprocess.run(["llvm-dlltool", "-m", "i386:x86-64", "-d", d, "-l", lib],
                            capture_output=True).returncode == 0
    ok_obj = subprocess.run(
        ["clang", "--target=x86_64-pc-windows-msvc", "-O1", "-c", imp_src, "-o", imp_obj],
        capture_output=True).returncode == 0
    if ok_lib and ok_obj and os.path.exists(lib):
        seeds["k32.lib"] = (open(lib, "rb").read(), "lib")
        good_lib = (lib, imp_obj)
    else:
        print("skipping: llvm-dlltool unavailable — import libraries NOT fuzzed")
    return seeds, good, good_lib


INTERESTING = [0, 1, 2, 0x7f, 0x80, 0xff, 0xffff, 0x7fffffff, 0x80000000,
               0xffffffff]


def mutate(data):
    return mutate_bytes(data, mutate_structured)


def mutate_structured(b):
    try:
        nsec = struct.unpack_from("<H", b, 2)[0]
        opt = struct.unpack_from("<H", b, 16)[0]
        val = random.choice(INTERESTING)
        what = random.random()
        if what < 0.12:                      # NumberOfSections
            struct.pack_into("<H", b, 2, val & 0xffff)
        elif what < 0.24:                    # PointerToSymbolTable
            struct.pack_into("<I", b, 8, val & 0xffffffff)
        elif what < 0.36:                    # NumberOfSymbols
            struct.pack_into("<I", b, 12, val & 0xffffffff)
        elif what < 0.44:                    # SizeOfOptionalHeader
            struct.pack_into("<H", b, 16, val & 0xffff)
        elif what < 0.52:                    # Machine (format dispatch)
            struct.pack_into("<H", b, 0, val & 0xffff)
        elif nsec and 20 + opt + nsec * 40 <= len(b):
            si = random.randrange(nsec)
            base = 20 + opt + si * 40
            field, size = random.choice([
                (8, 4),    # VirtualSize
                (12, 4),   # VirtualAddress
                (16, 4),   # SizeOfRawData
                (20, 4),   # PointerToRawData
                (24, 4),   # PointerToRelocations
                (32, 2),   # NumberOfRelocations
                (36, 4),   # Characteristics
            ])
            fmt = {2: "<H", 4: "<I"}[size]
            struct.pack_into(fmt, b, base + field, val & ((1 << (size * 8)) - 1))
    except Exception:
        b[random.randrange(len(b))] = random.randrange(256)


def ar_members(b):
    """Offsets of each ar member's 60-byte header, following the size field."""
    out, off = [], 8  # past "!<arch>\n"
    while off + 60 <= len(b):
        try:
            size = int(bytes(b[off + 48:off + 58]).decode("ascii", "replace").strip() or 0)
        except ValueError:
            break
        out.append((off, size))
        nxt = off + 60 + size + (size & 1)
        if nxt <= off:
            break
        off = nxt
    return out


def mutate_lib(data):
    """Archive- and short-import-aware mutation.

    The structured arm targets what the object arm cannot reach: the ASCII
    member sizes the ar walk trusts, the first linker member's big-endian
    symbol index, and the short-import records (magic 00 00 FF FF) whose
    size_of_data slices the name/dll strings out of the body.
    """
    b = bytearray(data)
    if len(b) < 64:
        return bytes(b)
    r = random.random()
    if r < 0.25:
        for _ in range(random.randint(1, 10)):
            b[random.randrange(len(b))] = random.randrange(256)
    elif r < 0.40:
        b = b[:random.randrange(1, len(b))]
    else:
        mem = ar_members(b)
        if not mem:
            b[random.randrange(len(b))] = random.randrange(256)
            return bytes(b)
        off, size = random.choice(mem)
        what = random.random()
        if what < 0.30:
            # ASCII size field: the ar walk's stride, and the body slice.
            val = random.choice(["4294967295", "-1", "999999999", "0", "18446744073709551615", "  x "])
            f = val.encode()[:10].ljust(10)
            b[off + 48:off + 58] = f
        elif what < 0.45:
            b[off:off + 16] = random.choice([b"/" + b" " * 15, b"//" + b" " * 14,
                                             b"/4294967295" + b" " * 5])
        else:
            body = off + 60
            if body + 20 <= len(b) and b[body:body + 4] == b"\x00\x00\xff\xff":
                pick = random.random()
                if pick < 0.4:      # size_of_data — slices name/dll out of body
                    struct.pack_into("<I", b, body + 12, random.choice(INTERESTING))
                elif pick < 0.7:    # type/name_type field
                    struct.pack_into("<H", b, body + 18, random.randrange(0x10000))
                else:               # ordinal/hint
                    struct.pack_into("<H", b, body + 16, random.randrange(0x10000))
            elif body + 8 <= len(b):
                # First linker member: BE symbol count, then BE offsets.
                struct.pack_into(">I", b, body, random.choice(INTERESTING))
    return bytes(b)


def main():
    budget = mutation_settings(BALD, sys.argv)
    seeds, good, good_lib = build_corpus()
    if not seeds:
        print("skipping: clang cannot emit COFF for *-pc-windows-msvc here")
        print("skipping: this is a loud skip, not a pass: the COFF reader was NOT fuzzed")
        sys.exit(0)
    def obj_modes(companion):
        return [["@IN@", companion], ["-shared", "@IN@", companion],
                ["--subsystem", "console", "@IN@", companion],
                ["--subsystem", "windows", "@IN@", companion]]
    # A mutated .lib is only meaningful next to an object that imports from it.
    lib_modes = []
    if good_lib:
        _, imp_obj = good_lib
        lib_modes = [[imp_obj, "@IN@"], ["--subsystem", "console", imp_obj, "@IN@"]]
    entry = ["-e", "mainCRTStartup"]
    per_seed = {name: [entry + mode for mode in (lib_modes if kind == "lib" else obj_modes(good[name]))]
                for name, (_, kind) in seeds.items()}
    if check_seeds({name: data for name, (data, _) in seeds.items()}, BALD, per_seed, WORK,
                   suffix_of=lambda name: ".lib" if seeds[name][1] == "lib" else ".obj"):
        print("harness error: fix the seeds or modes above")
        sys.exit(2)
    names = list(seeds)
    t0 = time.time(); n = linked = 0; seen = {}
    while time.time() - t0 < budget:
        name = random.choice(names)
        data, kind = seeds[name]
        if kind == "lib":
            m, suffix = mutate_lib(data), ".lib"
        else:
            m, suffix = mutate(data), ".obj"
        command = [BALD, "--no-fork", "-o", "@OUT@", *random.choice(per_seed[name])]
        linked += bool(run_mutation(WORK, seen, command, m, suffix=suffix))
        n += 1
    sys.exit(finish_mutations(n, seen, WORK, linked=linked))


if __name__ == "__main__":
    main()
