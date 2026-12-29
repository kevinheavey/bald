"""Train x64-hosted ARM64 output on Windows on Arm. Only exchange project files."""
from pathlib import Path
import os
import shutil
import subprocess
import sys

stage = sys.argv[1]
root = Path(os.environ["VCToolsInstallDir"])
tools = Path(shutil.which("cl.exe")).parent.with_name("arm64")
work = Path("D:/bald-pgo")
work.mkdir(exist_ok=True)


def run(*args, expected=0):
    result = subprocess.run(args, cwd=work, timeout=90)
    if result.returncode != expected:
        raise RuntimeError(f"{args} returned {result.returncode}")


if stage in ("train", "check"):
    run(work / "app.exe", expected=42)
    run(work / "app.exe", "extra", expected=43)
    if stage == "train" and not list(work.glob("*.pgc")):
        raise RuntimeError("no ARM64 training data")
else:
    os.environ["PATH"] = str(tools) + ";" + os.environ["PATH"]
    os.environ["BALD_C2_DLL"] = str(tools / "c2.dll")
    os.environ["LIB"] = ";".join(str(p.with_name("arm64") if p.name.lower() == "x64" else p)
                                 for p in map(Path, os.environ["LIB"].split(";")) if p.name)
    if stage == "build":
        (work / "main.c").write_text("int main(int n, char **v) { return n == 1 ? 42 : 43; }")
        run(tools / "cl.exe", "/nologo", "/O2", "/c", "/GL", "main.c")
    run(Path(sys.argv[2]).resolve(), "--flavor", "lld-link", "/ltcg", "/out:app.exe", "/machine:arm64",
        "/genprofile" if stage == "build" else "/useprofile", "main.obj")
    if stage == "optimize":
        run(tools / "pgomgr.exe", "/summary", "app.pgd")
