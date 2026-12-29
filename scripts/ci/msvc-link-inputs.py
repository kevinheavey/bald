"""Check Bald's lazy input translation for the explicit Microsoft LINK backend."""
from pathlib import Path
import os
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
    for alias in ("thin", "group"):
        inputs = ["thin.lib"] if alias == "thin" else ["/start-lib", "part.obj", "/end-lib"]
        for mode in ("/ltcg:pgi", "/ltcg:pgo"):
            run(*driver, mode, *inputs, "/out:legacy-" + alias + ".exe")
            run(work / ("legacy-" + alias + ".exe"), expected=42)
    folder = work / "libraries"
    folder.mkdir()
    run("llvm-ar.exe", "rcsT", "libraries/test.lib", "part.obj", "plugin.obj")
    for i, options in enumerate([["/libpath:libraries", "test.lib", "/includeglob:plugin_*"],
                                 ["/wholearchive:libraries/test.lib"],
                                 ["/wholearchive", "libraries/test.lib"]]):
        exe = work / f"search{i}.exe"
        for mode in ("/genprofile", "/useprofile"):
            run(*driver, *options, "/out:" + exe.name, mode)
            run(exe, expected=42)
    prior = os.environ["LIB"]
    os.environ["LIB"] = str(folder) + ";" + prior
    try:
        for mode in ("/genprofile", "/useprofile"):
            run(*driver, "test.lib", "/includeglob:plugin_*", "/out:lib.exe", mode)
            run(work / "lib.exe", expected=42)
    finally:
        os.environ["LIB"] = prior
    # Make the expanded command exceed CreateProcessW's limit.
    (work / "long.rsp").write_text('"/libpath:library path with spaces/"\n' * 1400 + 'part.obj "/out:large file.exe"')
    for mode in ("/genprofile", "/useprofile"):
        run(*driver, "@long.rsp", mode)
        run(work / "large file.exe", expected=42)
    run("cl.exe", "/nologo", "/c", "/O2", "part.c", "plugin.c")
    run("llvm-ar.exe", "rcsT", "indexed.lib", "part.obj", "plugin.obj")
    (work / "plugin.obj").unlink()
    for mode in ([], ["/genprofile"], ["/useprofile"]):
        run(*driver, "indexed.lib", "/out:indexed.exe", *mode)
        run(work / "indexed.exe", expected=42)
    for root in ("/include:plugin_one", "/wholearchive"):
        if not subprocess.run([*driver, "indexed.lib", root, "/out:missing.exe"], cwd=work).returncode:
            raise RuntimeError("accepted absent indexed member")
    print("Verified whole, search paths, long command and indexed thin inputs", flush=True)
    run("lib.exe", "/nologo", "/out:libraries/defaults.lib", "part.obj", "unused.obj")
    for mode in ([], ["/genprofile"]):
        result = subprocess.run([*driver, "/libpath:libraries", "/defaultlib:defaults", "/out:defaults.exe",
                                 "/includeoptional:unused", *mode], cwd=work, capture_output=True, timeout=90)
        if not result.returncode or b"absent" not in result.stdout + result.stderr:
            raise RuntimeError(f"optional default library was not selected: {result!r}")
    (work / "main.c").write_text('#pragma comment(lib,"defaults")\nint step(void); int main(void){return step();}')
    run("cl.exe", "/nologo", "/c", "/O2", "/GL", "main.c")
    result = subprocess.run([*driver, "/libpath:libraries", "/out:transitive.exe",
                             "/includeoptional:unused"], cwd=work, capture_output=True, timeout=90)
    if not result.returncode or b"absent" not in result.stdout + result.stderr:
        raise RuntimeError(f"transitive root was not selected: {result!r}")
    print("Verified explicit and transitive default libraries", flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        check(Path(sys.argv[1]).resolve(), Path(directory))
