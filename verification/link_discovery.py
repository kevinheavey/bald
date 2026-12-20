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


def invoke(linker, work, args):
    run = subprocess.run([linker, *args, "--trace", "--why-extract=why"], cwd=work,
                         env=dict(os.environ, BALD_CACHE="0", BALD_INTERNAL_REPLACE_SPACING="0", DEBUGINFOD_URLS=""),
                         capture_output=True, timeout=30)
    check(run.returncode == 0, f"{work}: {run.stderr!r}")
    return run


def collect(linker, work, args):
    run = invoke(linker, work, args)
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
        "primary_provider_for_s": ".globl s\ns: call t",
        "weak_provider_for_s": ".weak s\ns: call u",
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
    # Both providers need the GNU long-name table. The reported name
    # follows the chosen offset even when the member order is reversed.
    providers = ["primary_provider_for_s", "weak_provider_for_s", "tail", "back"]
    cases = [("entry", order) for order in permutations(providers)]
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


def replay(rows, failure=None, *, ordered=False):
    flags = ["ordered"] if ordered else []
    run = subprocess.run(["lean", "-DwarningAsError=true", "--run", REPLAY, *flags],
                         input="".join(rows), text=True, capture_output=True, timeout=120)
    if failure:
        check(run.returncode != 0 and failure in run.stderr, f"expected {failure}: {run}")
    else:
        check(run.returncode == 0, f"{run.stdout}\n{run.stderr}")
        print(run.stdout, end="")


def chronology(root, linker, observer, manifest):
    """Compare the observer with separate ordinary links of the same inputs."""
    root.mkdir()
    ordinary = root / "ld.lld"
    ordinary.symlink_to(linker)
    rows = captured(root, ordinary, manifest) + graphs(root, ordinary)
    for row in rows:
        directory, *args = row.split()
        work = Path(directory)
        private = work / "observed"
        private.mkdir()
        for name in args[len(FIXED):]:
            shutil.copyfile(work / name, private / name)
        result = invoke(observer, private, args)
        check(result.stdout == (work / "trace").read_bytes(), "observer changed file trace")
        for name in ("why", "out"):
            check((work / name).read_bytes() == (private / name).read_bytes(),
                  f"{work}: observer changed {name}")
        events = [s.removeprefix(b"BALD_PULL ") for s in result.stderr.splitlines()
                  if s.startswith(b"BALD_PULL ")]
        (work / "pulls").write_bytes(b"".join(s + b"\n" for s in events))
    replay(rows, ordered=True)
    path = root / "graph1" / "pulls"
    lines = path.read_text().splitlines(keepends=True)
    check(len(lines) == 3, "missing multi-pull control")
    for changed in (lines[1:], lines + lines[:1], lines[::-1],
                    [lines[0].replace("0 ", "9 ", 1), *lines[1:]],
                    [lines[0].rstrip() + "x\n", *lines[1:]]):
        path.write_text("".join(changed))
        replay([next(row for row in rows if row.split()[0] == str(path.parent))],
               "archive chronology mismatch", ordered=True)
    path.write_text("".join(lines))
    print("Rejected missing, duplicate, reversed, misattributed and renamed pulls.", flush=True)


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
