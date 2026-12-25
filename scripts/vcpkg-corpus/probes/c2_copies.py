"""Link /GL functions of which C2 makes special copies, as of Tcl's `TraverseWinTree`: `NAME$s$0`.

Bald must learn from C2 which source file each copy is from, for the PDB: also if two files have such a static function."""
import os
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent.parent))
import facts  # noqa: E402

HERE = Path.cwd()
# Like Tcl's: a recursive function that takes a callback and pointers which some callers leave out.
WALK = """#include <windows.h>
#include <stdio.h>
#include <string.h>
typedef int Visit(const char *from, const char *to, int kind, char *error);
{storage} int walk{public}(Visit *visit, char *from, char *to, char *error) {{
    WIN32_FIND_DATAA found; HANDLE handle; int result = 0; size_t length = strlen(from);
    DWORD attributes = GetFileAttributesA(from);
    if (attributes == INVALID_FILE_ATTRIBUTES) return visit(from, to, {n}, error);
    if (!(attributes & FILE_ATTRIBUTE_DIRECTORY)) return visit(from, to, 1, error);
    strcat(from, "\\\\*.*");
    handle = FindFirstFileA(from, &found);
    if (handle == INVALID_HANDLE_VALUE) {{ if (error) strcpy(error, from); return {n}; }}
    from[length] = 0;
    result = visit(from, to, 2, error);
    while (result == 0 && FindNextFileA(handle, &found)) {{
        if (found.cFileName[0] == '.') continue;
        strcat(strcat(from, "\\\\"), found.cFileName);
        if (to) strcat(strcat(to, "\\\\"), found.cFileName);
        result = walk{public}(visit, from, to, error);
        from[length] = 0;
    }}
    FindClose(handle);
    return result ? result : visit(from, to, 3, error);
}}
__declspec(noinline) static int copy(const char *from, const char *to, int kind, char *error) {{ return printf("%s %s %d {n}\\n", from, to, kind) < 0; }}
__declspec(noinline) static int drop(const char *from, const char *to, int kind, char *error) {{ if (error) *error = 0; return printf("%s %d {n}\\n", from, kind) < 0; }}
int copies{n}(char *from, char *to, char *error) {{ return walk{public}(copy, from, to, error); }}
int drops{n}(char *from, char *error) {{ return walk{public}(drop, from, NULL, error); }}
"""
MAIN = """int copies1(char *, char *, char *); int drops1(char *, char *);
int copies2(char *, char *, char *); int drops2(char *, char *);
int main(int count, char **words) {
    char from[4000] = ".", to[4000] = "x", error[4000]; int result = 0;
    from[0] = words[count - 1][0]; from[1] = 0;
    for (int i = 0; i < count; i++) result += copies1(from, to, error) + drops1(from, error) + copies2(from, to, error) + drops2(from, error);
    return result;
}
"""
CASES = {"static in both files": ("static", "static"), "public in one file": ("static", "")}


def run(*command):
    done = subprocess.run([str(c) for c in command], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=300)
    return done.returncode, [r for r in done.stdout.decode(errors="replace").splitlines() if r.strip()]


def main():
    linkers, failed = {"link": os.environ["REAL_LINK"], "bald": os.environ["BALD"]}, 0
    Path("main.c").write_text(MAIN)
    for i, (case, storages) in enumerate(CASES.items()):
        units = []
        for n, storage in enumerate(storages, 1):
            units.append(f"case{i}_{n}.c")
            Path(units[-1]).write_text(WALK.format(storage=storage, n=n, public="" if storage else "_public"))
        for j, how in enumerate((("/O2",), ("/O2", "/Gy-"), ("/O1",))):
            code, out = run("cl", "/nologo", "/c", "/GL", "/MD", "/Z7", "/D_CRT_SECURE_NO_WARNINGS", *how, "main.c", *units)
            print(f"{case}, {' '.join(how)}:", *(out if code else ()))
            objects, rows = ["main.obj", *(u.replace(".c", ".obj") for u in units)], {}
            # C2's object, to look at: an incremental link keeps it.
            run(linkers["link"], "/nologo", "/ltcg:incremental", "/debug", "/opt:ref", f"/ltcgout:{i}{j}.iobj", f"/out:{i}{j}.exe",
                f"/pdb:{i}{j}.pdb", *objects)
            for name, linker in linkers.items():
                exe = HERE / f"{i}{j}{name}.exe"
                code, out = run(linker, "/nologo", "/ltcg", "/debug", "/opt:ref", "/opt:icf", "/incremental:no", f"/out:{exe}",
                                f"/pdb:{exe.with_suffix('.pdb')}", *objects)
                print(f"    {name}: {code}", *out[:4])
                failed += code != 0
                if code == 0:
                    rows[name] = [r for r in facts.debugger(exe, exe.with_suffix(".pdb"))["functions"]
                                  if any(w in r for w in ("walk", "copy", "drop"))]
                    print(*(f"        {r}" for r in rows[name]), sep="\n")
            failed += len(rows) == 2 and rows["link"] != rows["bald"]
    return failed


if __name__ == "__main__":
    sys.exit(main())
