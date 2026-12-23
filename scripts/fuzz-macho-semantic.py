#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Semantic Mach-O fuzzer: keep the object parseable but corrupt relocation
packed fields (type / length / pcrel / extern) and r_address, plus symbol
values, to drive apply_relocs_arm64 / apply_relocs_x86_64. Builds its own corpus
with clang's Apple cross target; skips cleanly if unavailable.

Usage:  uv run --script scripts/fuzz-macho-semantic.py [seconds] [random-seed] [--bald PATH]
"""

import os, sys, random, struct, subprocess, tempfile, shutil

from fuzz_support import bald_binary, MACHO_PLATFORM, macho_companions, run_mutations, mutation_settings
from script_support import nothing_checked

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BALD = bald_binary(sys.argv, os.path.join(ROOT, "target", "release", "bald"))
WORK = tempfile.mkdtemp(prefix="bald-msemfuzz-")

SRC = ("extern int ext_fn(int);\nextern int ext_data;\n__thread int tv = 1;\n"
       "static int loc(int x){ return x*3; }\n"
       "int a(int x){ return ext_fn(loc(x)) + ext_data + tv; }\n"
       "long (*fp)(void) = (long(*)(void))a;\n"
       "const char *s = \"msem string\";\nlong arr[4] = {1,2,3,4};\n")

def build_corpus():
    c = os.path.join(WORK, "s.c"); open(c, "w").write(SRC)
    seeds = {}
    for name, tgt in [("s_arm64.o","arm64-apple-macos11"), ("s_x86.o","x86_64-apple-macos11")]:
        o = os.path.join(WORK, name)
        if subprocess.run(["clang","-target",tgt,"-O1","-c","-o",o,c], capture_output=True).returncode == 0:
            seeds[name] = open(o, "rb").read()
    return seeds

LC_SEGMENT_64 = 0x19
LC_SYMTAB = 0x2

def reloc_arrays(b):
    """(reloff, nreloc) for each section, plus (symoff, nsyms) for the symtab."""
    if len(b) < 32: return [], (0, 0)
    ncmds = struct.unpack_from("<I", b, 16)[0]
    off = 32; relocs = []; sym = (0, 0)
    for _ in range(min(ncmds, 10000)):
        if off + 8 > len(b): break
        cmd, cmdsize = struct.unpack_from("<II", b, off)
        if cmdsize < 8 or off + cmdsize > len(b): break
        if cmd == LC_SEGMENT_64 and off + 72 <= len(b):
            nsects = struct.unpack_from("<I", b, off + 64)[0]
            so = off + 72
            for _ in range(min(nsects, 1000)):
                if so + 80 > len(b): break
                reloff, nreloc = struct.unpack_from("<II", b, so + 64)
                if nreloc: relocs.append((reloff, nreloc))
                so += 80
        elif cmd == LC_SYMTAB and off + 24 <= len(b):
            symoff, nsyms = struct.unpack_from("<II", b, off + 8)
            sym = (symoff, nsyms)
        off += cmdsize
    return relocs, sym

def mutate(data):
    b = bytearray(data)
    relocs, (symoff, nsyms) = reloc_arrays(b)
    for _ in range(random.randint(1, 4)):
        if relocs and random.random() < 0.75:
            reloff, nreloc = random.choice(relocs)
            e = reloff + random.randrange(nreloc) * 8
            if e + 8 > len(b): continue
            what = random.random()
            if what < 0.35:  # r_address (first 4 bytes)
                struct.pack_into("<i", b, e, random.choice([0, 1, 2, 4, -1, 0x7fffffff, -0x80000000]))
            else:
                packed = struct.unpack_from("<I", b, e + 4)[0]
                symnum = packed & 0xffffff
                pcrel = (packed >> 24) & 1
                length = (packed >> 25) & 3
                extern = (packed >> 27) & 1
                rtype = (packed >> 28) & 0xf
                w = random.random()
                if w < 0.4: rtype = random.randrange(16)
                elif w < 0.7: length = random.randrange(4)
                elif w < 0.85: pcrel ^= 1
                else: extern ^= 1
                packed = (symnum & 0xffffff) | (pcrel << 24) | (length << 25) | (extern << 27) | (rtype << 28)
                struct.pack_into("<I", b, e + 4, packed)
        elif nsyms:
            s = symoff + random.randrange(nsyms) * 16
            if s + 16 > len(b): continue
            # nlist_64: n_strx(4) n_type(1) n_sect(1) n_desc(2) n_value(8)
            f = random.random()
            if f < 0.5:
                struct.pack_into("<Q", b, s + 8, random.choice([0, 1, 1<<31, 1<<63, (1<<64)-1]))
            else:
                b[s + 4] = random.randrange(256)  # n_type
        else:
            b[random.randrange(len(b))] = random.randrange(256)
    return bytes(b)

def modes(stub, companion):
    """Each seed's modes. Every unmutated seed links in each (checked at startup)."""
    def thin(arch):
        return [["-arch", arch, *MACHO_PLATFORM, "-dylib", "-undefined", "dynamic_lookup", "@IN@", stub],
                ["-arch", arch, *MACHO_PLATFORM, "@IN@", companion[arch], stub],
                ["-arch", arch, *MACHO_PLATFORM, "--icf=all", "@IN@", companion[arch], stub]]
    return {"s_arm64.o": thin("arm64"), "s_x86.o": thin("x86_64")}

def main():
    budget = mutation_settings(BALD, sys.argv)
    seeds = build_corpus()
    if not seeds:
        shutil.rmtree(WORK, ignore_errors=True)
        nothing_checked("clang Apple cross target not available")
    stub, companion = macho_companions(
        WORK, "int a(int);\nint ext_data = 2;\nint ext_fn(int x){ return x + ext_data; }\n"
              "int main(void){ return a(1); }\n")
    if len(companion) < 2:
        shutil.rmtree(WORK, ignore_errors=True)
        nothing_checked("clang Apple cross target not available")
    sys.exit(run_mutations(seeds, mutate, BALD, modes(stub, companion), WORK, budget, key_bytes=90))


if __name__ == "__main__":
    main()
