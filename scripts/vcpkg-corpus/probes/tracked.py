"""Link as MSBuild does, with its file tracker, and look at the tracker's lists.

The tracker's DLL writes a process's lists when that process exits. MSBuild reads
and deletes them once the linker has: they must all be there, closed and final."""
import os
import subprocess
import sys
import time
from pathlib import Path

HERE = Path.cwd()
MANY = "".join(f"struct S{i} {{ int first_{i}; }}; int many_{i}() {{ S{i} s{{}}; return s.first_{i}; }}\n" for i in range(3000))


def tracker():
    roots = [os.environ["VSINSTALLDIR"], r"C:\Program Files (x86)\Microsoft SDKs\Windows"]
    found = [p for r in roots for p in Path(r).rglob("Tracker.exe") if (p.parent / "FileTracker64.dll").is_file()]
    # The one for x64, if there are several.
    return sorted(found, key=lambda p: p.parent.name.lower() not in ("x64", "amd64"))[0]


def lists(where):
    """The bytes of each list, or why it can't be read by one who shares nothing."""
    out = {}
    for path in sorted(where.glob("*.tlog")):
        try:
            os.rename(path, path)
            out[path.name] = path.read_bytes()
        except OSError as e:
            out[path.name] = f"error {e.winerror}"
    return out


def main():
    linkers, failed = {"link": os.environ["REAL_LINK"], "bald": os.environ["BALD"]}, 0
    track = tracker()
    print(track)
    # More than 16 MiB, from which on Bald links in a worker process.
    Path("large.c").write_text("char large[24 << 20] = {1};\n")
    Path("main.cpp").write_text(MANY + 'extern "C" char large[]; int main(int n, char **) { return large[n] + many_7(); }\n')
    subprocess.run(["cl", "/nologo", "/c", "/Z7", "/MD", "large.c", "main.cpp"], check=True)
    for name, linker in linkers.items():
        for attempt in range(5):
            where = HERE / f"{name}{attempt}"
            where.mkdir()
            command = [track, "/d", track.parent / "FileTracker64.dll", "/i", where, "/c", linker, "/nologo", "/debug",
                       "/incremental:no", f"/out:{where / 'app.exe'}", f"/pdb:{where / 'app.pdb'}", "main.obj", "large.obj"]
            done = subprocess.run([str(c) for c in command], stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            at_once = lists(where)
            time.sleep(3)
            later = lists(where)
            text = {n: b.decode("utf-16", "replace").upper() for n, b in at_once.items() if isinstance(b, bytes)}
            read = any("LARGE.OBJ" in t for n, t in text.items() if ".read." in n)
            written = any("APP.EXE" in t for n, t in text.items() if ".write." in n)
            wrong = [n for n in {**at_once, **later} if at_once.get(n) != later.get(n) or isinstance(at_once.get(n), str)]
            print(f"{name}: {done.returncode}, {len(at_once)} lists, inputs listed: {read}, output listed: {written}, late: {wrong}")
            print(*(f"    {r}" for r in done.stdout.decode(errors="replace").splitlines()[:5]), sep="\n")
            failed += name == "bald" and (done.returncode != 0 or not read or not written or bool(wrong))
    return failed


if __name__ == "__main__":
    sys.exit(main())
