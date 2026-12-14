"""Capture real archive extraction reports and check them against the current ET_REL inputs."""

import argparse
from itertools import permutations
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


REPLAY = Path(__file__).with_name("LinkDiscoveryReplay.lean")
FIXED = ("--no-fork --threads=1 --stats -static --eh-frame-hdr --incremental "
         "--build-id=none -e _start -o out").split()


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def collect(linker, work, args):
    run = subprocess.run([linker, *args, "--trace", "--why-extract=why"], cwd=work,
                         env=dict(os.environ, BALD_CACHE="0", BALD_INTERNAL_REPLACE_SPACING="0", DEBUGINFOD_URLS=""),
                         capture_output=True, timeout=30)
    check(run.returncode == 0, f"{work}: {run.stderr!r}")
    (work / "trace").write_bytes(run.stdout)
    return " ".join([str(work), *args]) + "\n"


def captured(root, linker, manifest):
    rows = []
    for line in manifest.read_text().splitlines():
        route, previous, _, directory, *args = line.split()
        if "lib.a" not in args:
            continue
        files = args[len(FIXED):]
        check(route != "rejected" and args[:len(FIXED)] == FIXED and files[-1] == "lib.a"
              and all(re.fullmatch(r"[a-zA-Z0-9_]+\.o", f) for f in files[:-1]), line)
        work = root / f"revision{len(rows)}"
        work.mkdir()
        for name in files:
            shutil.copyfile(Path(directory) / name, work / name)
        rows.append(collect(linker, work, args))
        # A patch may use a different layout. Check both images in Lean
        # against the very same outcome of archive discovery.
        shutil.copyfile(previous, work / "historical")
    check(len(rows) == 5, "missing archive history revisions")
    return rows


def graphs(root, linker):
    # All archive orders for two providers of s. One path returns through
    # u to s, the other through t and u. A fourth member stays unselected.
    bodies = {
        "entry": ".globl _start\n_start: call s",
        "strong": ".globl s\ns: call t",
        "weak": ".weak s\ns: call u",
        "tail": ".globl t\nt: call u",
        "back": ".globl u\nu: call s",
        "pair": ".globl s,t\ns: ret\nt: ret",
        "both": ".globl _start\n_start: call s\ncall t",
        # Keep an undefined weak reference in the ELF symbol table
        # without asking the static checker to place a missing target.
        "optional": '.globl _start\n_start: ret\n.section .unused,""\n.weak s\n.quad s',
    }
    for name, asm in bodies.items():
        subprocess.run(["as", "--64", "-o", f"{name}.o", "-"], cwd=root,
                       input=".text\n" + asm + "\n", text=True, check=True, timeout=15)
    cases = [("entry", order) for order in permutations(["strong", "weak", "tail", "back"])]
    cases += [("both", ["pair", "tail"]), ("optional", ["pair"])]
    rows = []
    for i, (entry, members) in enumerate(cases):
        work = root / f"graph{i}"
        work.mkdir()
        subprocess.run(["ar", "rcsD", work / "lib.a", *(f"{m}.o" for m in members)],
                       cwd=root, check=True, timeout=15)
        shutil.copyfile(root / f"{entry}.o", work / "entry.o")
        rows.append(collect(linker, work, [*FIXED, "entry.o", "lib.a"]))
    return rows


def replay(rows, failure=None):
    run = subprocess.run(["lean", "-DwarningAsError=true", "--run", REPLAY],
                         input="".join(rows), text=True, capture_output=True, timeout=120)
    if failure:
        check(run.returncode != 0 and failure in run.stderr, f"expected {failure}: {run}")
    else:
        check(run.returncode == 0, f"{run.stdout}\n{run.stderr}")
        print(run.stdout, end="")


def controls(row):
    work = Path(row.split()[0])
    trace = (work / "trace").read_bytes()
    why = (work / "why").read_bytes()
    first, *rest = why.splitlines(keepends=True)
    check(len(rest) == 1 and b"caller0.o\tlib.a(left.o)\ttarget" in rest[0], "missing control case")
    for name, original, mutations in [
        ("trace", trace, [trace.replace(b"left.o", b"right.o"), trace + b"lib.a(right.o)\n"]),
        ("why", why, [first, why + rest[0], why.replace(b"caller0", b"caller1"),
                      why.replace(b"left.o", b"right.o"), why.replace(b"target", b"other")]),
    ]:
        for bad in mutations:
            (work / name).write_bytes(bad)
            replay([row], "archive report mismatch")
        (work / name).write_bytes(original)
    # The next revision still selects left.o but changes the instructions.
    historical = work / "historical"
    saved = historical.read_bytes()
    shutil.copyfile(work.parent / "revision1" / "out", historical)
    replay([row], "observed bytes do not implement current source")
    historical.write_bytes(saved)
    print("Rejected seven report changes and a mismatched historical executable.")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--linker", type=Path, required=True)
    cli.add_argument("manifest", type=Path)
    args = cli.parse_args()
    with tempfile.TemporaryDirectory(prefix="link-discovery-") as tmp:
        root = Path(tmp).resolve()
        linker = root / "ld.lld"
        linker.symlink_to(args.linker.resolve(strict=True))
        rows = captured(root, linker, args.manifest) + graphs(root, linker)
        replay(rows)
        controls(rows[0])


if __name__ == "__main__":
    main()
