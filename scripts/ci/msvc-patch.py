"""Stage an archived Hostarm64 compiler and verify automatic helper discovery."""
from pathlib import Path
import os
import runpy
import subprocess
import sys

bald = Path(sys.argv[1]).resolve()
key = sys.argv[2]
root = Path("target", key).resolve()
cross = key.startswith("arm64-x64-")
tools = root / "bin" / ("Hostarm64/x64" if cross else "Hostx64/arm64")
runpy.run_path("scripts/ci/msvc-ltcg-tools.py")["stage"](tools, key)
env = dict(os.environ, PATH=str(tools) + ";" + os.environ["PATH"], VCTOOLSINSTALLDIR=str(root),
           BALD_C2_DLL=str(tools / "c2.dll"), BALD_CACHE=str(root / "cache"))
env.pop("VCToolsInstallDir", None)
if not cross:
    env["LIB"] = ";".join(str(p.with_name("arm64") if p.name.lower() == "x64" else p)
                          for p in map(Path, env["LIB"].split(";")) if p.name)
source = root / "entry.c"
source.write_text("void entry(void) {}" if cross else "int main(void) {return 42;}")
subprocess.run([tools / "cl.exe", "/nologo", "/GL", "/O2", "/GS-", "/c", *([] if cross else ["/arm64EC"]), source],
               cwd=root, env=env, check=True)
driver = [bald, "--flavor", "lld-link", "/ltcg", "/time", *(["/entry:entry", "/nodefaultlib"] if cross else []),
          "/subsystem:console", "entry.obj", "/out:test.exe", "/machine:" + ("x64" if cross else "arm64ec")]


def run(reject):
    proc = subprocess.run(driver, cwd=root, env=env, capture_output=True)
    log = proc.stdout + proc.stderr
    print(log[-1200:], flush=True)
    if reject:
        if not proc.returncode or b"validate-msvc-c2" not in log:
            raise RuntimeError("unlisted compiler was not rejected")
    elif proc.returncode or b"pe-c2-replay:" not in log:
        raise RuntimeError("expected early replay")


run(True)
subprocess.run(["pwsh", "-File", "scripts/validate-msvc-c2.ps1", "-Bald", bald,
                *([] if cross else ["-Arm64EC"])], env=env, check=True)
subprocess.run(driver, cwd=root, env=env, check=True)
run(False)
helper = next(bald.parent.glob("bald-c2-bc26-" + ("arm64-x64" if cross else "arm64ec") + "-*.exe"))
hidden = helper.with_suffix(".saved")
helper.rename(hidden)
try:
    run(True)
finally:
    hidden.rename(helper)
