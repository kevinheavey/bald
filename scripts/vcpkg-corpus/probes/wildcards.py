"""What `*` and `?` in the names of inputs mean to each linker, and the order of the files. LuaJIT links lj_*.obj."""
import os
import re
import subprocess
import sys
from pathlib import Path

NAMES = ["b1", "a10", "a2", "B3", "a_1", "a-1", "ab", "sub/a1", "sub/z.x"]
CASES = {
    "star": ["a*.obj"], "all": ["*.obj"], "any extension": ["a1*"], "star dot star": ["*.*"], "question": ["a?.obj"],
    "questions": ["a??.obj"], "upper case": ["A*.OBJ"], "in a directory": ["sub\\a*.obj"], "with slashes": ["sub/*.obj"],
    "a directory's name": ["s*\\a1.obj"], "dotted": [".\\a*.obj"], "twice the same": ["a*.obj", "ab.obj"], "no such": ["none*.obj"],
    "no such beside another": ["ab.obj", "none*.obj"], "no extension": ["a*"], "library": ["ab.obj", "l*.lib"],
    "library in /libpath": ["ab.obj", "/libpath:libs", "far*.lib"], "object in /libpath": ["ab.obj", "/libpath:sub", "z*.obj"],
    "/wholearchive": ["ab.obj", "/wholearchive:l*.lib"], "/defaultlib": ["ab.obj", "/defaultlib:l*.lib"], "quoted": ['"a*.obj"'],
}


def run(command):
    done = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=300)
    return done.returncode, [r for r in done.stdout.decode(errors="replace").splitlines() if r.strip()]


def main():
    linkers = {"link": os.environ["REAL_LINK"], "lld": os.environ["LLD"], "bald": os.environ["BALD"]}
    Path("sub").mkdir()
    Path("libs").mkdir()
    # Each object gives .order$a its name: sections of one name stay in the order of their files.
    text = '#pragma section(".order", read)\n__declspec(allocate(".order")) extern const char {0}[] = "<{1}>";\n#pragma comment(linker, "/include:{0}")\n'
    for i, name in enumerate([*NAMES, "l1", "l2", "libs/far1"]):
        Path("x.c").write_text(text.format(f"name{i}", name))
        code, out = run(["cl", "/nologo", "/c", "x.c", f"/Fo{name}.obj"])
        if code:
            print(*out, sep="\n")
        if name.split("/")[-1].startswith(("l", "far")):
            run(["lib", "/nologo", f"/out:{name}.lib", f"{name}.obj"])
            Path(f"{name}.obj").unlink()
    Path("x.c").unlink()
    Path("x.obj").unlink(missing_ok=True)
    for case, words in CASES.items():
        print(f"{case}: {' '.join(words)}")
        for name, linker in linkers.items():
            for way in ("arguments", "response file"):
                out = Path("out.dll")
                out.unlink(missing_ok=True)
                line = " ".join(["/nologo /dll /noentry /nodefaultlib /noimplib /out:out.dll", *words])
                Path("r.rsp").write_text(line)
                command = f'"{linker}" {line}' if way == "arguments" else f'"{linker}" @r.rsp'
                code, said = run(command)
                found = re.findall(rb"<([\w/.-]+)>", out.read_bytes()) if out.exists() else []
                print(f"    {name}, {way}: {code}", b" ".join(found).decode(), *said[:3], sep=" | ")
    return 0


if __name__ == "__main__":
    sys.exit(main())
