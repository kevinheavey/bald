"""Check Bald's lazy input translation for the explicit Microsoft LINK backend."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def check(bald, work):
    def run(*args, expected=0):
        proc = subprocess.run(args, cwd=work, capture_output=True, timeout=90)
        if proc.returncode != expected:
            raise RuntimeError(f"{args}: {proc!r}")

    (work / "main.c").write_text("int step(void); int main(void) {return step();}")
    (work / "part.c").write_text("int step(void) {return 42;}")
    (work / "unused.c").write_text("int absent(void); int unused(void) {return absent();}")
    (work / "plugin.c").write_text("int plugin_one(void) {return 1;} int other(void) {return 2;}")
    run("cl.exe", "/nologo", "/c", "/O2", "/GL", "main.c", "part.c", "unused.c", "plugin.c")
    run("llvm-ar.exe", "rcsT", "thin.lib", "part.obj", "unused.obj", "plugin.obj")
    driver = [bald, "--flavor", "lld-link", "/ltcg", "--msvc-ltcg=" + shutil.which("link.exe"), "main.obj"]
    for tag, inputs in (("thin", ["thin.lib"]),
                        ("group", ["/start-lib", "part.obj", "unused.obj", "plugin.obj", "/end-lib"])):
        exe = work / (tag + ".exe")
        flags = [*driver, *inputs, "/out:" + exe.name, "/includeoptional:missing", "/includeglob:plugin_*",
                 "/includeoptional:other"]
        for mode in ([], ["/genprofile"], ["/useprofile"]):
            exe.unlink(missing_ok=True)
            run(*flags, *mode)
            run(exe, expected=42)
        for root in ("/includeoptional:unused", "/includeglob:unu*"):
            result = subprocess.run([*flags, root], cwd=work, capture_output=True, timeout=90)
            if not result.returncode or b"absent" not in result.stdout + result.stderr:
                raise RuntimeError(f"did not select optional member: {result!r}")
        print("Verified LINK and PGO", tag, flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        check(Path(sys.argv[1]).resolve(), Path(directory))
