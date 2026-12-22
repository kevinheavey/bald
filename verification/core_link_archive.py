"""Compare the shared archive reader with the tools that write archives."""

import os
from pathlib import Path
import subprocess
import tempfile

from link_reference_tools import require, run

REPLAY = Path(os.environ["LEAN_PATH"], "CoreLinkReplay")
LONG = "sub/a_name_longer_than_sixteen_bytes.o"


def read(path, failure=None):
    """The offset, name, path and contents of each member."""
    with tempfile.TemporaryDirectory() as out:
        rows = run(REPLAY, "archive", str(path), out, failure=failure)
        if failure:
            return None
        rows = [row.split("\t") for row in rows.splitlines()]
        return [(int(offset), bytes(map(int, name.split())), where, Path(out, str(i)).read_bytes())
                for i, (offset, name, where) in enumerate(rows)]


def objects(cc):
    names = ["one.o", LONG, "sp ace.o", "na\u00efve_and_longer_than_sixteen.o", "sixteen_bytes.oo"]
    for i, name in enumerate(names):
        source = Path("source.c")
        source.write_text(f"int value{i}[{i+1}] = {{{i+1}}}; int f{i}(void) {{ return {i}; }}")
        Path(name).parent.mkdir(exist_ok=True)
        run(cc, "-c", str(source), "-o", name)
    return names


def check(archive, files, thin=False):
    rows = read(archive)
    names = [f if thin else Path(f).name for f in files]
    require([r[1] for r in rows] == [os.fsencode(n) for n in names], (archive, rows))
    require([r[2] for r in rows] == [f"./{n}" if thin else f"{archive}({n})" for n in names], (archive, rows))
    require([r[3] for r in rows] == [Path(f).read_bytes() for f in files], archive)
    data = Path(archive).read_bytes()
    require(all(data[r[0]+58:r[0]+60] == b"`\n" for r in rows), archive)


def written():
    """Archives of known files from each writer."""
    files = objects("gcc")
    Path("odd.txt").write_bytes(b"odd")
    Path("empty").write_bytes(b"")
    files += ["odd.txt", "empty"]
    for form in ("gnu", "bsd", "darwin"):
        for index in ("", "S"):
            name = f"{form}{index}.a"
            run("llvm-ar", f"--format={form}", f"rc{index}", name, *files)
            if form != "darwin":
                check(name, files)
                continue
            # Darwin's tools pad the contents of members to eight bytes.
            rows = read(name)
            require([r[1] for r in rows] == [os.fsencode(Path(f).name) for f in files], rows)
            require(all(r[3].startswith(Path(f).read_bytes()) and not r[3][Path(f).stat().st_size:].strip(b"\n\0")
                        for r, f in zip(rows, files, strict=True)), name)
    for tool in ("ar", "llvm-ar"):
        run(tool, "rc", f"{tool}.a", *files)
        check(f"{tool}.a", files)
        run(tool, "rcT", f"thin-{tool}.a", *files)
        check(f"thin-{tool}.a", files, thin=True)
    run("ar", "rc", "none.a")
    check("none.a", [])
    # A name in the index of a BSD archive is an ordinary name elsewhere.
    Path("__.SYMDEF").write_bytes(b"text")
    run("ar", "rcS", "index.a", "one.o", "__.SYMDEF")
    check("index.a", ["one.o", "__.SYMDEF"])
    Path("sub", "outer.a").unlink(missing_ok=True)
    run("ar", "rcT", "sub/outer.a", "one.o")
    require(read("sub/outer.a")[0][2:] == ("sub/../one.o", Path("one.o").read_bytes()), "thin path")
    # GNU ar lists the members of an archive that it adds to a thin one.
    run("ar", "rcT", "nested.a", "one.o", "ar.a")
    rows = read("nested.a")
    require([r[2] for r in rows] == ["./one.o"]+[f"./ar.a({Path(f).name})" for f in files], rows)
    require([r[3] for r in rows] == [Path(f).read_bytes() for f in ["one.o", *files]], "nested.a")

    # Rewriting a thin archive leaves the slash of a 15-byte name behind the
    # position of the name in the table, as in Linux's vmlinux.a.
    Path("fifteen_chars.o").write_bytes(Path("one.o").read_bytes())
    run("ar", "rcST", "moved.a", "fifteen_chars.o", "one.o")
    run("ar", "mPiST", "fifteen_chars.o", "moved.a", "one.o")
    require(b" /" in Path("moved.a").read_bytes(), "no leftover slash")
    require([r[1] for r in read("moved.a")] == [b"one.o", b"fifteen_chars.o"], "moved.a")

    coff = objects("x86_64-w64-mingw32-gcc")
    run("llvm-lib", "/out:coff.lib", *coff)
    # Like Microsoft's lib, it keeps paths and stores the last file first.
    rows = read("coff.lib")
    coff.reverse()
    require([r[1] for r in rows] == [os.fsencode(f) for f in coff], [r[:3] for r in rows])
    require([r[3] for r in rows] == [Path(f).read_bytes() for f in coff], "coff.lib")
    return ["gnu.a", "bsd.a", "darwin.a", "thin-ar.a", "coff.lib"]


def installed():
    """Libraries from other people's builds."""
    found = [run("gcc", "-print-file-name=libc.a").strip(), run("gcc", "-print-file-name=libgcc.a").strip()]
    for name in ("libkernel32.a", "libmsvcrt.a", "libgcc.a", "libstdc++.a"):
        found.append(run("x86_64-w64-mingw32-gcc", f"-print-file-name={name}").strip())
    rust = Path(run("rustc", "--print", "target-libdir").strip())
    found += map(str, rust.glob("libstd-*.rlib"))
    require(len(found) == 7 and all(Path(f).is_absolute() for f in found), found)
    for path in found:
        rows = read(path)
        names = run("llvm-ar", "t", path).splitlines()
        require([Path(os.fsdecode(r[1])).name for r in rows] == [Path(n).name for n in names], path)
        contents = subprocess.run(["llvm-ar", "p", path], check=True, capture_output=True).stdout
        require(b"".join(r[3] for r in rows) == contents, path)
    return len(found)


def damaged(archives):
    """A broken file is an error or another archive, but never a crash."""
    def attempt(data):
        Path("broken.a").write_bytes(data)
        with tempfile.TemporaryDirectory() as out:
            p = subprocess.run([REPLAY, "archive", "broken.a", out], text=True, capture_output=True, timeout=20)
        require(p.returncode == 0 or p.returncode == 1 and p.stderr.startswith("core-link:"), p)
    for path in archives:
        data = Path(path).read_bytes()
        step = max(1, len(data)//40)
        for i in [*range(0, 200, 7), *range(200, len(data), step)]:
            attempt(data[:i])
            attempt(data[:i]+b"\xff"*4+data[i+4:])
    data = Path("gnu.a").read_bytes()
    for text, new in (
        ("invalid archive header", data[:66]+b"x\n"+data[68:]),
        ("invalid archive number", data[:8+48]+b"12x       "+data[8+58:]),
        ("truncated", data[:-8]),
        ("not an archive", b"!<arch>"),
    ):
        Path("broken.a").write_bytes(new)
        read("broken.a", failure=text)


def main():
    with tempfile.TemporaryDirectory() as tmp:
        os.chdir(tmp)
        archives = written()
        count = installed()
        damaged(archives)
        os.chdir("/")
    print(f"read archives of every format and {count} installed libraries")


if __name__ == "__main__":
    main()
