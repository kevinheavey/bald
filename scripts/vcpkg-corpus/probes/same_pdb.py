"""Link with /PDB naming the PDB that the compiler wrote the objects' types to.

CMake projects do this by giving COMPILE_PDB_NAME and the target one name and
directory. Shows each linker's answer to a first link, a second one, and one
after a source was compiled again, and keeps every PDB."""
import os
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path.cwd()
SOURCES = {
    "a.c": "struct first { int x; char y[EXTRA]; };\nint other(struct first *);\n"
           "int main(void) { struct first f = {3}; return other(&f) - 3; }\n",
    "b.c": "struct first { int x; char y[1]; };\nunion second { int u; long v; };\n"
           "int other(struct first *f) { union second s; s.u = f->x; return s.u; }\n",
}


def run(where, *command):
    done = subprocess.run([str(c) for c in command], cwd=where, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=300)
    text = done.stdout.decode(errors="replace").strip()
    print(f"  {Path(command[0]).name} {' '.join(map(str, command[1:]))}: {done.returncode}")
    for line in text.splitlines()[:12]:
        print(f"      {line}")
    return done.returncode


def compile(where, extra, *names):
    return run(where, "cl", "/nologo", "/c", "/Zi", "/MD", f"/DEXTRA={extra}", "/Fdsame.pdb", *names)


def main():
    linkers = {"link": os.environ["REAL_LINK"], "lld": os.environ["LLD"], "bald": os.environ["BALD"]}
    for name, linker in linkers.items():
        print(f"{name}:")
        where = HERE / name
        where.mkdir()
        for source, text in SOURCES.items():
            (where / source).write_text(text)
        steps = [("compiled", lambda: compile(where, 1, *SOURCES)), ("linked", None), ("again", None),
                 ("recompiled", lambda: compile(where, 2, "a.c")), ("relinked", None)]
        for i, (step, action) in enumerate(steps):
            code = action() if action else run(
                where, linker, "/nologo", "/debug", "/incremental:no", "/out:same.exe", "/pdb:same.pdb", "a.obj", "b.obj")
            if not action and code == 0:
                run(where, where / "same.exe")
            if (where / "same.pdb").exists():
                shutil.copy2(where / "same.pdb", where / f"{i}-{step}.pdb")
            else:
                print("      no same.pdb")
    return 0


if __name__ == "__main__":
    sys.exit(main())
