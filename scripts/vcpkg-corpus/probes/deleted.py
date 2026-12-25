"""Delete an image and its PDB before a link, as Cargo does: Bald puts back the copies that it kept beside its cache."""
import os
import subprocess
import sys
from pathlib import Path

HERE = Path.cwd()


def files(where):
    for path in sorted(p for p in where.rglob("*") if p.is_file() and p.suffix != ".obj"):
        info = path.stat()
        yield f"{path.relative_to(where)}: {info.st_size} bytes, file {info.st_ino:x}, {info.st_nlink} names, modified {info.st_mtime_ns // 100 % 10**10}"


def main():
    failed = 0
    unit = HERE / "entry.c"
    for case, extra in (("in one process", ["--no-fork"]), ("with a worker", [])):
        where = HERE / case.replace(" ", "-")
        where.mkdir()
        outputs = [where / "app.exe", where / "app.pdb"]
        large = where / "large.obj"

        def compile(value):
            unit.write_text(f"int entry(void) {{ return {value}; }}\n")
            subprocess.run(["cl", "/nologo", "/c", "/Z7", "/GS-", "/Gy", f"/Fo{where / 'entry.obj'}", str(unit)], check=True, stdout=subprocess.DEVNULL)

        compile(42)
        (HERE / "large.c").write_text("char large[24 << 20] = {1};\n")
        subprocess.run(["cl", "/nologo", "/c", "/Z7", f"/Fo{large}", "large.c"], check=True, stdout=subprocess.DEVNULL)
        for step, change, delete, wanted in (("first", None, [], ""), ("again", None, [], "null-link"), ("no PDB", None, outputs[1:], "null-link"),
                                             ("no image", None, outputs[:1], "null-link"), ("neither", None, outputs, "null-link"),
                                             ("changed, neither", 43, outputs, "patch-link"), ("changed", 44, [], "patch-link")):
            for path in delete:
                path.unlink()
            if change:
                compile(change)
            done = subprocess.run([os.environ["BALD"], *extra, "/nologo", "/entry:entry", "/subsystem:console", "/nodefaultlib", "/debug",
                                   "/incremental", "--stats", f"/out:{outputs[0]}", f"/pdb:{outputs[1]}", str(where / "entry.obj"), str(large)],
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            text = done.stdout.decode(errors="replace")
            ok = done.returncode == 0 and wanted in text and subprocess.run([str(outputs[0])]).returncode == (change or 42)
            failed += not ok
            print(f"{case}, {step}: {'ok' if ok else 'WRONG'}, exit {done.returncode}")
            print(*(f"    {r}" for r in text.splitlines() if any(w in r for w in ("declined", "error", "-link:", "skipped", "restor"))), sep="\n")
            print(*(f"        {r}" for r in files(where)), sep="\n")
    return failed


if __name__ == "__main__":
    sys.exit(main())
