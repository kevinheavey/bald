#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Fuzz bald's ar/thin-archive parser (archive.rs): mutate member headers
(ASCII size/name fields), the long-name table, and the magic. Flags
panic/signal/hang.

Usage:  uv run --script scripts/fuzz-archive.py [seconds] [random-seed] [--bald PATH]
"""

import os, sys, random, subprocess, tempfile, time

from fuzz_support import bald_binary, check_seeds, finish_mutations, mutation_settings, run_mutation

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BALD = bald_binary(sys.argv, os.path.join(ROOT, "target", "release", "bald"))
WORK = tempfile.mkdtemp(prefix="bald-arfuzz-")
AR_MAGIC = b"!<arch>\n"; THIN_MAGIC = b"!<thin>\n"


def build_corpus():
    # A member with a long name (>15 chars) populates the // long-name table.
    open(os.path.join(WORK, "short.c"), "w").write("int short_fn(void){return 1;}\n")
    long_c = os.path.join(WORK, "a_really_long_member_name.c")
    open(long_c, "w").write("int a_really_long_member_name_fn(void){return 2;}\n")
    subprocess.run(["cc", "-c", "-o", os.path.join(WORK, "short.o"),
                    os.path.join(WORK, "short.c")], check=True)
    subprocess.run(["cc", "-c", "-o", os.path.join(WORK, "long.o"), long_c], check=True)
    open(os.path.join(WORK, "main.c"), "w").write(
        "extern int short_fn(void);int main(void){return short_fn();}\n")
    subprocess.run(["cc", "-c", "-o", os.path.join(WORK, "main.o"),
                    os.path.join(WORK, "main.c")], check=True)
    seeds = {}
    reg = os.path.join(WORK, "regular.a")
    subprocess.run(["ar", "rcs", reg, os.path.join(WORK, "short.o"),
                    os.path.join(WORK, "long.o")], check=True)
    seeds["regular.a"] = open(reg, "rb").read()
    thin = os.path.join(WORK, "thin.a")
    if subprocess.run(["ar", "rcsT", thin, os.path.join(WORK, "short.o"),
                       os.path.join(WORK, "long.o")], capture_output=True).returncode == 0:
        seeds["thin.a"] = open(thin, "rb").read()
    return seeds, os.path.join(WORK, "main.o")


def header_offsets(data):
    offs = []
    if not (data.startswith(AR_MAGIC) or data.startswith(THIN_MAGIC)):
        return offs
    pos = 8
    while pos + 60 <= len(data):
        if data[pos + 58:pos + 60] != b"`\n":
            break
        offs.append(pos)
        try:
            size = int(data[pos + 48:pos + 58].decode("ascii", "replace").strip() or "0")
        except ValueError:
            break
        thin = data.startswith(THIN_MAGIC)
        name = data[pos:pos + 16]
        body = 0 if (thin and not name.startswith(b"//")) else size
        pos += 60 + body + (body & 1)
    return offs


INT_STRS = [b"0", b"-1", b"99999999999", b"4294967296", b"          ",
            b"garbage!!!!", b"18446744073709551615", b"        -1"]


def mutate(data):
    b = bytearray(data)
    r = random.random()
    offs = header_offsets(bytes(b))
    if offs and r < 0.6:
        h = random.choice(offs); what = random.random()
        if what < 0.4:
            b[h + 48:h + 58] = random.choice(INT_STRS).ljust(10)[:10]
        elif what < 0.7:
            b[h:h + 16] = random.choice(
                [b"/999999    ", b"//         ", b"/ ", b"/SYM64/  ",
                 b"\xff" * 16, b"/-1        "]).ljust(16)[:16]
        else:
            b[h + 58:h + 60] = random.choice([b"  ", b"\x00\x00", b"`x"])
    elif r < 0.75:
        b[0:8] = random.choice([AR_MAGIC, THIN_MAGIC, b"!<arch>\x00", b"garbage!"])
    elif r < 0.9:
        for _ in range(random.randint(1, 8)):
            if b:
                b[random.randrange(len(b))] = random.randrange(256)
    else:
        b = b[:random.randrange(0, len(b) + 1)]
    return bytes(b)


def main():
    budget = mutation_settings(BALD, sys.argv)
    seeds, main_o = build_corpus()
    mode = ["-e", "main", main_o, "@IN@"]
    if check_seeds(seeds, BALD, [mode], WORK, suffix_of=lambda _: ".a"):
        print("harness error: fix the seeds or modes above")
        sys.exit(2)
    names = list(seeds)
    t0 = time.time(); n = linked = 0; seen = {}
    while time.time() - t0 < budget:
        command = [BALD, "--no-fork", "-o", "@OUT@", *mode]
        linked += bool(run_mutation(WORK, seen, command, mutate(seeds[random.choice(names)]),
                                    suffix=".a", cwd=WORK, encoded_signals=False))
        n += 1
    sys.exit(finish_mutations(n, seen, WORK, linked=linked))


if __name__ == "__main__":
    main()
