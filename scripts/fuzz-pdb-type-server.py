#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Mutation fuzzer for type-server PDBs: an object whose `.debug$T` is an
LF_TYPESERVER2 record names a PDB holding its types, which `/DEBUG` reads.

The seed is lld's own type-server test: two objects and the `ts.pdb` they
name (`pdb-type-server-simple-*.yaml`). Each case mutates `ts.pdb`, mostly
through its MSF structure (superblock, directory, stream sizes and blocks,
the info stream, the TPI and IPI headers and records, the DBI header and
module records), and links it beside the objects, which find it by name.
Flags crashes, panics and hangs. Address space is capped, so a corrupt count
that sizes an allocation aborts here as it would under Windows' commit limit
(a TypeIndexEnd of 0xffffffff once requested 34 GB).

Usage:  uv run --script scripts/fuzz-pdb-type-server.py [seconds] [random-seed] [--bald PATH]
"""

import os, random, shutil, subprocess, sys, tempfile, time

from fuzz_pe_fields import pdb_fields, set_field
from fuzz_support import bald_binary, finish_mutations, mutate_bytes, mutation_settings, run_directory_case
from script_support import nothing_checked

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BALD = bald_binary(sys.argv, os.path.join(ROOT, "target", "release", "bald" + (".exe" if os.name == "nt" else "")))
WORK = tempfile.mkdtemp(prefix="bald-fuzz-type-server-")
INPUTS = os.path.join(ROOT, "crates/bald/tests/pe_upstream/lld/fixtures/lld/test/COFF/Inputs")
MEMORY = 4 << 30
MODES = [["-debug:noghash"], ["-debug:ghash"], ["-debug"], ["-debug", "-opt:ref"]]


def build_seed(case):
    """a.obj and b.obj, which name ts.pdb, in `case`; returns ts.pdb's bytes."""
    steps = [["yaml2obj", os.path.join(INPUTS, f"pdb-type-server-simple-{name}.yaml"), "-o",
              os.path.join(case, f"{name}.obj")] for name in "ab"]
    steps.append(["llvm-pdbutil", "yaml2pdb", os.path.join(INPUTS, "pdb-type-server-simple-ts.yaml"),
                  "-pdb", os.path.join(WORK, "ts.pdb")])
    for step in steps:
        if shutil.which(step[0]) is None or subprocess.run(step, capture_output=True).returncode != 0:
            return None
    with open(os.path.join(WORK, "ts.pdb"), "rb") as f:
        return f.read()


def command(mode):
    return [BALD, "-flavor", "lld-link", "--no-fork", "a.obj", "b.obj", "-entry:main", "-nodefaultlib",
            "-out:t.exe", "-pdb:t.pdb", *mode]


def main():
    budget = mutation_settings(BALD, sys.argv)
    case = os.path.join(WORK, "case")
    os.makedirs(case)
    seed = build_seed(case)
    if seed is None:
        nothing_checked("yaml2obj or llvm-pdbutil unavailable — type-server PDBs NOT fuzzed")
    fields = pdb_fields(seed)
    with open(os.path.join(case, "ts.pdb"), "wb") as f:
        f.write(seed)
    failures = []
    for mode in MODES:
        result = subprocess.run(command(mode), cwd=case, capture_output=True)
        if result.returncode != 0:
            failures.append(f"{' '.join(mode)}: {result.stderr.decode(errors='replace').strip()[:160]}")
    print(f"seeds: {len(MODES) - len(failures)} of {len(MODES)} modes link unmutated ({len(fields)} PDB fields)")
    if failures:
        print("harness error: the unmutated type server must link\n  " + "\n  ".join(failures))
        sys.exit(2)

    def structured(b):
        for _ in range(random.randint(1, 3)):
            set_field(b, fields)

    crashes = os.path.join(WORK, "crashes")
    os.makedirs(crashes)
    deadline = time.monotonic() + budget
    cases = linked = 0
    seen = {}
    while time.monotonic() < deadline:
        data = mutate_bytes(seed, structured, cutoffs=(0.15, 0.22, 0.27))
        with open(os.path.join(case, "ts.pdb"), "wb") as f:
            f.write(data)
        mode = random.choice(MODES)
        linked += bool(run_directory_case(seen, command(mode), case, crashes, data, mode=mode, memory=MEMORY,
                                          accepted=lambda err: b"LNK4099" not in err))
        for output in ("t.exe", "t.pdb"):
            try:
                os.unlink(os.path.join(case, output))
            except OSError:
                pass
        cases += 1
    # "Linked" counts the mutants the link read as a type server, not those
    # it set aside with LNK4099.
    sys.exit(finish_mutations(cases, seen, WORK, linked=linked))


if __name__ == "__main__":
    main()
