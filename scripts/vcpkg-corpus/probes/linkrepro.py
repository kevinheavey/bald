"""What link.exe's /LINKREPRO and /LINKREPROFULLPATHRSP keep of a link with /GL objects, for which LLD's /reproduce is of no use."""
import os
import subprocess
import sys
from pathlib import Path

CASES = {
    "full paths alone": ["/linkreprofullpathrsp:full.rsp"],
    "copies": ["/linkrepro:repro"],
    "both": ["/linkrepro:repro", "/linkreprofullpathrsp:full.rsp"],
}


def run(command):
    done = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=300)
    return done.returncode, done.stdout.decode(errors="replace").splitlines()


def text(path):
    data = path.read_bytes()
    return data.decode("utf-16" if data[:2] in (b"\xff\xfe", b"\xfe\xff") else "utf-8-sig", "replace")


def main():
    Path("a.c").write_text('#pragma comment(lib, "far.lib")\nint far_one(void), near_one(void);\n__declspec(dllexport) int f(void) { return far_one()+near_one(); }\n')
    Path("d.c").write_text("int g(void) { return 1; }\n")
    Path("near.c").write_text("int near_one(void) { return 2; }\n")
    Path("far.c").write_text("int far_one(void) { return 3; }\n")
    Path("n.c").write_text("int native(void) { return 4; }\n")
    Path("a.def").write_text("EXPORTS\n  g\n  native\n")
    Path("a.rc").write_text('1 RCDATA { "text" }\n')
    Path("a.manifest").write_text('<assembly xmlns="urn:schemas-microsoft-com:asm.v1" manifestVersion="1.0"/>\n')
    Path("libs").mkdir()
    for command in (["cl", "/nologo", "/c", "/O2", "/GL", "/Zi", "/Fdtypes.pdb", "a.c", "d.c", "near.c", "far.c"], ["cl", "/nologo", "/c", "/O2", "/Zi", "/Fdnative.pdb", "n.c"],
                    ["rc", "/nologo", "a.rc"], ["lib", "/nologo", "/ltcg", "/out:near.lib", "near.obj"], ["lib", "/nologo", "/ltcg", "/out:libs/far.lib", "far.obj"]):
        code, out = run(command)
        if code:
            print(command, *out, sep="\n")
            return 1
    for case, options in CASES.items():
        for path in (Path("full.rsp"), *Path("repro").glob("*")):
            path.unlink(missing_ok=True)
        Path("repro").mkdir(exist_ok=True)
        for path in Path().glob("out.*"):
            path.unlink()
        Path("r.rsp").write_text("/nologo /dll /out:out.dll /debug /opt:ref /def:a.def /manifest:embed /manifestinput:a.manifest /libpath:libs a.obj d.obj n.obj near.lib a.res "
                                 +" ".join(options))
        code, out = run([os.environ["REAL_LINK"], "@r.rsp"])
        print(f"{case}: exit code {code}, made {sorted(p.name for p in Path().glob('out.*'))}", *out[:10], sep="\n    ")
        print("  copies:", *(f"{p.name} {p.stat().st_size}" for p in sorted(Path("repro").glob("*"))), sep="\n    ")
        for path in (Path("full.rsp"), *Path("repro").glob("*.rsp")):
            print(f"  {path}:", *(text(path).splitlines() if path.exists() else ["not there"]), sep="\n    ")
    return 0


if __name__ == "__main__":
    sys.exit(main())
