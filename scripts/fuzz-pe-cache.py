#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Mutation fuzzer for what an incremental PE relink reads back: the output
image and PDB it patches, and the cache files beside them.

Each case makes one incremental `/DEBUG` link, corrupts one of its
files (the image through its headers and directories, the PDB through its
MSF structure, a cache file through its words and length) with the file's
times kept, so the relink trusts it, swaps in an edited input, and relinks.
The relink may patch, link in full, or fail cleanly; it must not crash,
panic or hang. Address space is capped, so a corrupt count that sizes an
allocation aborts here as it would under Windows' commit limit.

Each case links afresh in place: a copied output has new change times, so
its relink rightly declines to patch. The harness first checks that an
uncorrupted relink patches (`patch-link:` under `--stats`), or it would be
fuzzing full links, and reports the share of corrupted relinks that still
patch as "linked".

Usage:  uv run --script scripts/fuzz-pe-cache.py [seconds] [random-seed] [--bald PATH]
"""

import os, random, shutil, subprocess, sys, tempfile, time

from fuzz_pe_fields import pdb_fields, pe_fields, set_field
from fuzz_support import bald_binary, finish_mutations, mutate_bytes, mutation_settings, run_directory_case
from script_support import nothing_checked

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BALD = bald_binary(sys.argv, os.path.join(ROOT, "target", "release", "bald" + (".exe" if os.name == "nt" else "")))
WORK = tempfile.mkdtemp(prefix="bald-fuzz-pe-cache-")
MEMORY = 4 << 30
SOURCES = {
    "a": "extern int f(int);\nint g_a = 3;\nint main(void) { return f(g_a); }\n",
    "b": "int g_b[4] = {1, 2, 3, 4};\nint f(int x) { return x + g_b[1]; }\n",
    # The edit: new code, data and types, which the patch must place.
    "b2": "struct S { int s; short t; };\nint g_b[4] = {1, 2, 3, 4};\nstruct S g_c = {9, 1};\n"
          "int f(int x) { return x * 2 + g_b[2] + g_c.s; }\n",
}
INPUTS = ("a.obj", "cur.obj", "b2.obj")
# Relative, so a kept case replays where it is.
ENV = {**os.environ, "BALD_CACHE": "cache"}


COMMAND = [BALD, "-flavor", "lld-link", "--no-fork", "--stats", "a.obj", "cur.obj", "/entry:main",
           "/nodefaultlib", "/debug", "/incremental", "/out:out.exe"]


def build(objects):
    for name, source in SOURCES.items():
        path = os.path.join(WORK, f"{name}.c")
        with open(path, "w") as f:
            f.write(source)
        result = subprocess.run(["clang", "--target=x86_64-pc-windows-msvc", "-g", "-gcodeview", "-O1", "-c",
                                 path, "-o", os.path.join(objects, f"{name}.obj")], capture_output=True)
        if result.returncode:
            return False
    return True


def prepare(objects, case):
    """A first link of the original input in `case`, then the edited input
    in place, newer than the link. Returns whether the link succeeded."""
    shutil.rmtree(case, ignore_errors=True)
    os.makedirs(case)
    for name in ("a.obj", "b2.obj"):
        shutil.copyfile(os.path.join(objects, name), os.path.join(case, name))
    shutil.copyfile(os.path.join(objects, "b.obj"), os.path.join(case, "cur.obj"))
    if subprocess.run(COMMAND, cwd=case, env=ENV, capture_output=True).returncode:
        return False
    later = os.stat(os.path.join(case, "out.exe")).st_mtime_ns + 2_000_000_000
    shutil.copyfile(os.path.join(case, "b2.obj"), os.path.join(case, "cur.obj"))
    os.utime(os.path.join(case, "cur.obj"), ns=(later, later))
    return True


def corrupt(path, maps):
    """Corrupt `path` in place, keeping its times, so the relink trusts it."""
    with open(path, "rb") as f:
        data = f.read()
    fields = maps.get(os.path.basename(path)) or [(offset, 4) for offset in range(0, max(len(data) - 3, 0), 4)]

    def structured(b):
        for _ in range(random.randint(1, 3)):
            set_field(b, fields)

    mutated = mutate_bytes(data, structured, min_size=8, cutoffs=(0.25, 0.4, 0.5))
    times = os.stat(path)
    with open(path, "wb") as f:
        f.write(mutated)
    os.utime(path, ns=(times.st_atime_ns, times.st_mtime_ns))
    return mutated


def main():
    budget = mutation_settings(BALD, sys.argv)
    objects, case = os.path.join(WORK, "objects"), os.path.join(WORK, "case")
    os.makedirs(objects)
    if shutil.which("clang") is None or not build(objects):
        nothing_checked("clang cannot emit COFF with CodeView here — the PE cache NOT fuzzed")
    if not prepare(objects, case):
        print("harness error: the first link failed")
        sys.exit(2)
    targets = sorted(name for name in os.listdir(case)
                     if name not in INPUTS and os.path.isfile(os.path.join(case, name)))
    maps = {}
    for name, fields in (("out.exe", pe_fields), ("out.pdb", pdb_fields)):
        with open(os.path.join(case, name), "rb") as f:
            maps[name] = fields(f.read())
    check = subprocess.run(COMMAND, cwd=case, env=ENV, capture_output=True)
    if check.returncode or b"patch-link:" not in check.stderr:
        print("harness error: an uncorrupted relink must patch\n  "
              + check.stderr.decode(errors="replace").strip()[-400:])
        sys.exit(2)
    print(f"seeds: an uncorrupted relink patches; corrupting {len(targets)} files: {' '.join(targets)}")
    crashes = os.path.join(WORK, "crashes")
    os.makedirs(crashes)
    deadline = time.monotonic() + budget
    cases = linked = 0
    seen = {}
    while time.monotonic() < deadline:
        if not prepare(objects, case):
            print("harness error: the first link failed")
            sys.exit(2)
        target = random.choice(targets)
        data = corrupt(os.path.join(case, target), maps)
        linked += bool(run_directory_case(seen, COMMAND, case, crashes, data, mode=(target,), memory=MEMORY,
                                          env=ENV, accepted=lambda err: b"patch-link:" in err))
        cases += 1
    shutil.rmtree(objects, ignore_errors=True)
    shutil.rmtree(case, ignore_errors=True)
    sys.exit(finish_mutations(cases, seen, WORK, linked=linked))


if __name__ == "__main__":
    main()
