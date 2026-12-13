#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Fuzz bald's text parsers: --version-script (version_script.rs) and the
GROUP/INPUT linker-script subset (input.rs). Flags panic/signal/hang.

Usage:  uv run --script scripts/fuzz-text.py [seconds] [random-seed] [--bald PATH]
"""

import os, sys, random, subprocess, tempfile, time

from fuzz_support import bald_binary, check_seeds, finish_mutations, mutation_settings, run_mutation

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BALD = bald_binary(sys.argv, os.path.join(ROOT, "target", "release", "bald"))
WORK = tempfile.mkdtemp(prefix="bald-textfuzz-")

VS_SEEDS = [
    b"LIBV_1.0 {\n global: a; b_*; c[0-9]*;\n local: *;\n};\n",
    b"{ global: a; local: *; };\n",
    b"V1 { global: a; }; V2 { global: b_impl; } V1;\n",
    b"/* c */ LIB { global:\n a;\n # line\n local: *; };\n",
    b'V1 { global: "a"; "b_*"; local: *; };\n',
    b"V1 { global: a*; }; V2 { global: b_*; local: [ac]*; *; } V1;\n",
]
LS_SEEDS = [b"GROUP ( lib.o )\n", b"INPUT(lib.o)\n",
            b"GROUP ( lib.o lib.a )\n", b"/* c */ INPUT ( lib.o )\n"]
LS_SEEDS += [
    b'OUTPUT_FORMAT("elf64-x86-64") GROUP(lib.o AS_NEEDED("lib.a"))\n',
    b"TARGET(elf64-x86-64) INPUT(GROUP(lib.o) AS_NEEDED(lib.o))\n",
]
TOKENS = [b"{", b"}", b";", b":", b"global", b"local", b"*", b"[", b"]", b"-",
          b"(", b")", b"GROUP", b"INPUT", b'"', b"\\", b"\n", b"a", b"/*", b"*/",
          b"AS_NEEDED", b"extern", b"C++", b"0", b"-l", b" "]


def build_corpus():
    cpath = os.path.join(WORK, "lib.c")
    open(cpath, "w").write("int a(void){return 1;}\nint b_impl(void){return 2;}\n"
                           "int c123(void){return 3;}\n")
    lib = os.path.join(WORK, "lib.o")
    subprocess.run(["cc", "-c", "-fpic", "-o", lib, cpath], check=True)
    # Seeds that name a second input name this archive: a second lib.o would
    # stop every mutant at a duplicate definition.
    subprocess.run(["ar", "rcs", os.path.join(WORK, "lib.a"), lib], check=True)
    return lib


def mutate(data):
    b = bytearray(data)
    for _ in range(random.randint(1, 6)):
        if not b:
            b = bytearray(b"{")
        r = random.random()
        if r < 0.3:
            b[random.randrange(len(b))] = random.randrange(256)
        elif r < 0.5:
            i = random.randrange(len(b))
            b[i:i] = random.choice(TOKENS)
        elif r < 0.65:
            b = b[:random.randrange(0, len(b) + 1)]
        elif r < 0.8:
            b += random.choice(TOKENS) * random.randint(50, 5000)
        else:
            i = random.randrange(len(b))
            b[i:i] = random.choice(TOKENS)
    return bytes(b)


def main():
    budget = mutation_settings(BALD, sys.argv)
    lib = build_corpus()
    # The linker-script seeds name lib.o themselves.
    modes = {"vs": ["-shared", lib, "--version-script=@IN@"], "ls": ["-shared", "@IN@"]}
    seeds = {f"{kind}{i}": data for kind, group in (("vs", VS_SEEDS), ("ls", LS_SEEDS))
             for i, data in enumerate(group)}
    # GROUP nested in INPUT is a syntax error, deliberately.
    nested = {f"ls{i}" for i, data in enumerate(LS_SEEDS) if b"INPUT(GROUP" in data}
    if check_seeds(seeds, BALD, {name: [modes[name[:2]]] for name in seeds}, WORK,
                   suffix_of=lambda _: ".txt", rejected=nested):
        print("harness error: fix the seeds or modes above")
        sys.exit(2)
    t0 = time.time(); n = linked = 0; seen = {}
    while time.time() - t0 < budget:
        if random.random() < 0.7:
            kind, data = "vs", random.choice(VS_SEEDS)
        else:
            kind, data = "ls", random.choice(LS_SEEDS)
        linked += bool(run_mutation(WORK, seen, [BALD, "--no-fork", "-o", "@OUT@", *modes[kind]], mutate(data),
                                    suffix=".txt", cwd=WORK, encoded_signals=False))
        n += 1
    sys.exit(finish_mutations(n, seen, WORK, linked=linked))


if __name__ == "__main__":
    main()
