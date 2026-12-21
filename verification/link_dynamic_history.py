"""Compare repaired exports and versioned imports with fresh Lean DSOs and glibc loads."""

import argparse
from contextlib import chdir
from pathlib import Path
import shutil
import subprocess
import tempfile

from dyn_incremental import assemble, corrupt, link, live_manifest, provider
from link_dynamic import observe
from link_reference_tools import require, run


def revision(work, reference, i, expected, libraries=()):
    cold = work / f"{i}.cold"
    args = ["-z", "now", "-shared", "-soname", "app.so", work / "main.o", *(work / lib for lib in libraries)]
    run(reference, "-o", cold, *args)
    run(reference, "--check", cold, *args)
    route, log = link(work, True, libraries)
    require(route == expected, f"{work.name}/{i}: expected {expected}, got {route}\n{log}")
    run(reference, "--compare-data", work / "warm", *args)
    shutil.copyfile(work / "warm", work / f"{i}.warm")
    with (work / "routes").open("a") as out:
        print(route, i, file=out)


def exports(work, reference):
    cases = [
        ("full", 3, 7), ("null", 3, 7), ("patch", 5, 7),
        ("patch", 5, 9), ("patch", -17, 23), ("patch", 3, 7),
    ]
    for i, (route, count, answer) in enumerate(cases):
        if route != "null":
            assemble(work, "main.o", f"""
.text
.globl answer
.type answer,@function
answer: mov ${answer},%eax
ret
.size answer,.-answer
.data
.p2align 6
.globl count
.type count,@object
count: .quad {count}
.size count,.-count
.section .note.GNU-stack,"",@progbits
""")
        revision(work, reference, i, route)
        for side in ("warm", "cold"):
            observe(work / f"{i}.{side}", """x = c.c_long.in_dll(lib, 'count')
print(x.value, c.addressof(x) % 64, lib.answer())
x.value += 1
print(c.c_long.in_dll(lib, 'count').value)""", f"{count} 0 {answer}\n{count+1}")
    # A previous self-consistent publication has stale data after the reversion.
    run(reference, "--compare-data", work / "4.warm", "-z", "now", "-shared", "-soname", "app.so",
        work / "main.o", failure="dynamic observations differ")
    corrupt(work, 3, "wrong-hash", ".gnu.hash", 28, 2)
    corrupt(work, 3, "wrong-code", ".text", 1, 1)
    corrupt(work, 4, "wrong-data", ".data", 0, 1)
    corrupt(work, 4, "wrong-size", ".dynsym", 24+16, 1)
    return len(cases)


def imports(work, reference):
    provider(work)
    cases = [
        ("full", ("one",)),
        ("null", ("one",)),
        ("replace", ("one", "two")),
        ("replace", ("one", "two", "three")),
        ("replace", ("one", "three")),
        ("replace", ("one", "three", "four")),
        ("replace", ("three", "four", "one")),
        ("replace", ("one",)),
        ("full", ("three",)),
        ("null", ("three",)),
        ("replace", ("three", "one")),
    ]
    for i, (expected, names) in enumerate(cases):
        if expected != "null":
            assemble(work, "main.o", f"""
.data
.globl slots
.type slots,@object
slots: .quad {",".join(names)}
.size slots,.-slots
.text
.globl slot_count
.type slot_count,@function
slot_count:
.cfi_startproc
mov ${len(names)},%eax
ret
.cfi_endproc
.size slot_count,.-slot_count
.section .note.GNU-stack,"",@progbits
""")
        revision(work, reference, i, expected, ["lib.so"])
        live_manifest(work, i, names)
        with chdir(work):
            for side in ("warm", "cold"):
                observe(f"{i}.{side}", "print(lib.slot_count())", str(len(names)))
    corrupt(work, 2, "wrong-hash", ".gnu.version_r", 16, 1)
    corrupt(work, 4, "retired-index", ".gnu.version", 4, 7)
    return len(cases)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--linker", required=True, type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as root:
        def check(series):
            work = Path(root) / series.__name__
            work.mkdir()
            (work / "ld.lld").symlink_to(args.linker.resolve(strict=True))
            return series(work, args.reference.resolve(strict=True))

        data, pointers = check(exports), check(imports)
        replay = Path(__file__).with_name("DynIncrementalReplay.lean")
        subprocess.run(["lean", "-DwarningAsError=true", "--run", replay, "--reference", root], check=True)
        print(f"Checked {data+pointers} warm/Lean revisions and {2*data+4*pointers} glibc loads")


if __name__ == "__main__":
    main()
