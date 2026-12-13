#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Mutation fuzzer for bald's input parsing.

Feeds malformed ELF objects/archives/shared-objects to the release binary and
flags any run that crashes (signal), panics (Rust unwind, exit 101), or hangs.
A linker must reject bad input with a clean error and never do any of those.

Usage:  uv run --script scripts/fuzz.py [seconds] [random-seed] [--bald PATH]

Builds its own corpus with the system compiler on first run.
"""


import os, sys, random, struct, subprocess, tempfile, shutil

from fuzz_support import bald_binary, run_mutations, mutation_settings, mutate_bytes

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BALD = bald_binary(sys.argv, os.path.join(ROOT, "target", "release", "bald"))
WORK = tempfile.mkdtemp(prefix="bald-fuzz-")


def build_corpus():
    cc = shutil.which("cc") or "cc"
    src = os.path.join(WORK, "a.c")
    open(src, "w").write(
        "__thread int tls_v = 7;\n"
        "int common_v;\n"
        "extern int ext_fn(int);\n"
        "int helper(int x){ return ext_fn(x) + x*2; }\n"
        "const char *msg = \"corpus string for the merge section\";\n"
        "int arr[10] = {1,2,3};\n"
        # ICF fold fodder: identical twins + a distinct one + a string
        # literal reference, so a mutant exercises the fold refinement,
        # FDE, and merge-fragment walkers.
        "int twin_a(int x){ return x*7+3; }\n"
        "int twin_b(int x){ return x*7+3; }\n"
        "int twin_c(int x){ return x*9+1; }\n"
        "extern int use_str(const char*);\n"
        "int refs_a(void){ return use_str(\"icf literal one\"); }\n"
        "int refs_b(void){ return use_str(\"icf literal one\"); }\n"
    )
    seeds = {}
    for name, flags in [("pic", ["-fpic"]), ("np", ["-fno-pic"])]:
        o = os.path.join(WORK, f"obj_{name}.o")
        subprocess.run([cc, "-c", *flags, "-o", o, src], check=True)
        seeds[f"obj_{name}.o"] = open(o, "rb").read()
    ar = os.path.join(WORK, "lib.a")
    subprocess.run(["ar", "rcs", ar,
                    os.path.join(WORK, "obj_pic.o"),
                    os.path.join(WORK, "obj_np.o")], check=True)
    seeds["lib.a"] = open(ar, "rb").read()
    so = os.path.join(WORK, "lib.so")
    subprocess.run([cc, "-shared", "-fpic", "-o", so, src], check=False)
    if os.path.exists(so):
        seeds["lib.so"] = open(so, "rb").read()
    # The companion defines what the seeds import and an entry point, so an
    # unmutated seed links and mutants reach layout, ICF and relocation.
    support = os.path.join(WORK, "support.c")
    open(support, "w").write(
        "int helper(int); int refs_a(void); int twin_a(int); int twin_b(int);\n"
        "int ext_fn(int x){ return x + 1; }\n"
        "int use_str(const char *s){ return s[0]; }\n"
        "void _start(void){ helper(1); refs_a(); twin_a(2); twin_b(3); for (;;); }\n"
    )
    good = os.path.join(WORK, "support.o")
    subprocess.run([cc, "-c", "-O1", "-fpic", "-ffreestanding", "-fno-stack-protector",
                    "-o", good, support], check=True)
    return seeds, good


INTERESTING = [0, 1, 2, 0x7f, 0x80, 0xff, 0xffff, 0x7fffffff, 0x80000000,
               0xffffffff, 0xfffffffffffffff, 0xffffffffffffffff]


def mutate(data):
    return mutate_bytes(data, mutate_structured)


def mutate_structured(b):
    try:
        e_shoff = struct.unpack_from("<Q", b, 0x28)[0]
        e_shentsize = struct.unpack_from("<H", b, 0x3a)[0]
        e_shnum = struct.unpack_from("<H", b, 0x3c)[0]
        val = random.choice(INTERESTING)
        what = random.random()
        if what < 0.15:
            struct.pack_into("<Q", b, 0x28, val & 0xffffffffffffffff)
        elif what < 0.3:
            struct.pack_into("<H", b, 0x3c, val & 0xffff)
        elif what < 0.4:
            struct.pack_into("<H", b, 0x38, val & 0xffff)
        elif e_shentsize and e_shnum and e_shoff + e_shentsize * e_shnum <= len(b):
            si = random.randrange(e_shnum)
            base = e_shoff + si * e_shentsize
            field, size = random.choice([
                (0x04, 4), (0x08, 8), (0x18, 8), (0x20, 8),
                (0x28, 4), (0x2c, 4), (0x38, 8)])
            fmt = {4: "<I", 8: "<Q"}[size]
            struct.pack_into(fmt, b, base + field, val & ((1 << (size * 8)) - 1))
    except Exception:
        b[random.randrange(len(b))] = random.randrange(256)


def main():
    budget = mutation_settings(BALD, sys.argv)
    seeds, good = build_corpus()
    # --icf=all/safe route mutants through the ICF parsers (fde_index,
    # merge_fragment, addrsig ULEB decoder — hand-rolled walkers over
    # attacker-controlled .eh_frame / merge / SHT_LLVM_ADDRSIG bytes).
    # Every unmutated seed links in each of its modes (checked at startup):
    # non-PIC code cannot go into -shared, an archive needs a referencing
    # object, and a shared object needs an executable to link against it.
    executable = [["@IN@", "@GOOD@"], ["--icf=all", "@IN@", "@GOOD@"],
                  ["--icf=safe", "@IN@", "@GOOD@"], ["--gc-sections", "@IN@", "@GOOD@"]]
    modes = {
        "obj_pic.o": executable + [["-pie", "@IN@", "@GOOD@"], ["-shared", "@IN@"],
                                   ["--icf=all", "-shared", "@IN@"]],
        "obj_np.o": executable,
        "lib.a": [["@GOOD@", "@IN@"], ["--icf=all", "--gc-sections", "@GOOD@", "@IN@"]],
        "lib.so": [["@GOOD@", "@IN@"], ["-pie", "@GOOD@", "@IN@"]],
    }
    sys.exit(run_mutations(seeds, mutate, BALD, modes, WORK, budget, good=good))


if __name__ == "__main__":
    main()
