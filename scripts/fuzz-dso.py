#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Fuzz bald's shared-object reader and .eh_frame parser with structure-rich
seeds: a versioned DSO (.gnu.version_d / verdef), the system libc (a heavily
versioned DSO), and a C++ object carrying rich .eh_frame / .gcc_except_table /
COMDAT groups. Exercises dynamic.rs and eh_frame.rs. Flags panic/signal/hang.

Usage:  uv run --script scripts/fuzz-dso.py [seconds] [random-seed] [--bald PATH]
"""

import os, sys, random, struct, subprocess, tempfile, time, shutil

from fuzz_support import bald_binary, check_seeds, finish_mutations, mutation_settings, run_mutation
from script_support import nothing_checked

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BALD = bald_binary(sys.argv, os.path.join(ROOT, "target", "release", "bald"))
WORK = tempfile.mkdtemp(prefix="bald-dsofuzz-")

CPP = """
#include <stdexcept>
template<class T> T tw(T a){ return a + a; }
struct B { virtual ~B(){} virtual int f()=0; };
struct D : B { int f() override { return 7; } };
int risky(int x){ if(x<0) throw std::runtime_error("neg"); return tw(x); }
int run(){ D d; try { return risky(d.f()); } catch(const std::exception&e){ return -1; } }
"""


def build_corpus():
    seeds = {}
    cpp = os.path.join(WORK, "cpp.cpp")
    open(cpp, "w").write(CPP)
    o = os.path.join(WORK, "cpp.o")
    if subprocess.run(["c++", "-O1", "-fpic", "-c", cpp, "-o", o], capture_output=True).returncode == 0:
        seeds["cpp.o"] = open(o, "rb").read()
    # Versioned DSO (verdef).
    vc = os.path.join(WORK, "v.c")
    open(vc, "w").write("int pub(int x){return x+1;}\nint intern(int x){return x*2;}\n")
    vmap = os.path.join(WORK, "v.map")
    open(vmap, "w").write("LIBV_2.0 {\n global: pub;\n local: *;\n};\n")
    so = os.path.join(WORK, "libv.so")
    if subprocess.run(["cc", "-shared", "-fpic", f"-Wl,--version-script={vmap}",
                       "-Wl,-soname,libv.so.1", "-o", so, vc],
                      capture_output=True).returncode == 0:
        seeds["libv.so"] = open(so, "rb").read()
    # The system libc: a heavily versioned DSO (rich verneed/verdef + symbols).
    libc = subprocess.run(["cc", "-print-file-name=libc.so.6"],
                          capture_output=True, text=True).stdout.strip()
    if libc and os.path.exists(libc):
        seeds["libc.so"] = open(libc, "rb").read()
        PARTNERS["libv.so"] = libc
    PARTNERS["libc.so"] = so
    # A user object referencing the DSOs so they are actually parsed.
    open(os.path.join(WORK, "m.c"), "w").write(
        "extern int pub(int);\nint puts(const char*);\n"
        "int main(void){ puts(\"x\"); return pub(1); }\n")
    subprocess.run(["cc", "-c", "-fpic", "-o", os.path.join(WORK, "m.o"),
                    os.path.join(WORK, "m.c")], check=True)
    return seeds, os.path.join(WORK, "m.o")


INT = [0, 1, 0x7f, 0xff, 0xffff, 0x7fffffff, 0xffffffff, 0xffffffffffffffff]


def mutate(data):
    b = bytearray(data)
    if len(b) < 64:
        return bytes(b)
    r = random.random()
    if r < 0.4:
        for _ in range(random.randint(1, 10)):
            b[random.randrange(len(b))] = random.randrange(256)
    elif r < 0.5:
        b = b[:random.randrange(1, len(b))]
    else:
        try:
            e_shoff = struct.unpack_from("<Q", b, 0x28)[0]
            e_shent = struct.unpack_from("<H", b, 0x3a)[0]
            e_shnum = struct.unpack_from("<H", b, 0x3c)[0]
            if e_shent and e_shnum and e_shoff + e_shent * e_shnum <= len(b):
                si = random.randrange(e_shnum); base = e_shoff + si * e_shent
                field, sz = random.choice([(0x18, 8), (0x20, 8), (0x28, 4),
                                           (0x2c, 4), (0x38, 8)])
                struct.pack_into({4: "<I", 8: "<Q"}[sz], b, base + field,
                                 random.choice(INT) & ((1 << (sz * 8)) - 1))
        except Exception:
            b[random.randrange(len(b))] = random.randrange(256)
    return bytes(b)


# m.o imports from both DSOs; an executable links each with the other.
PARTNERS = {}


def modes(path, name, mo):
    """Every unmutated seed links in each of these (checked at startup)."""
    if name.endswith(".so"):
        executable = [mo, path, PARTNERS[name]] if PARTNERS.get(name) else [
            "--unresolved-symbols=ignore-all", mo, path]
        return [[BALD, "--no-fork", "-o", "@OUT@", *executable],
                [BALD, "--no-fork", "-shared", "-o", "@OUT@", mo, path]]
    return [[BALD, "--no-fork", "-shared", "-o", "@OUT@", path],
            [BALD, "--no-fork", "-shared", "--gc-sections", "--icf=all", "-o", "@OUT@", path],
            # No C++ runtime here: the executable leaves its imports unresolved.
            [BALD, "--no-fork", "-e", "_Z3runv", "--unresolved-symbols=ignore-all", "-o", "@OUT@", path]]


def main():
    budget = mutation_settings(BALD, sys.argv)
    seeds, mo = build_corpus()
    if not seeds:
        shutil.rmtree(WORK, ignore_errors=True)
        nothing_checked("no corpus could be built")
    # check_seeds supplies the program, --no-fork and -o itself.
    per_seed = {name: [[a for a in command[2:] if a not in ("-o", "@OUT@")] for command in modes("@IN@", name, mo)]
                for name in seeds}
    if check_seeds(seeds, BALD, per_seed, WORK):
        print("harness error: fix the seeds or modes above")
        sys.exit(2)
    names = list(seeds)
    t0 = time.time(); n = linked = 0; seen = {}
    while time.time() - t0 < budget:
        name = random.choice(names)
        m = mutate(seeds[name])
        command = random.choice(modes("@IN@", name, mo))
        linked += bool(run_mutation(WORK, seen, command, m, suffix=os.path.splitext(name)[1],
                                    encoded_signals=False))
        n += 1
    sys.exit(finish_mutations(n, seen, WORK, linked=linked))


if __name__ == "__main__":
    main()
