"""Use native Windows on Arm C2 to build and run Intel /GL programs."""
from pathlib import Path
import argparse
import os
import subprocess
import shutil
import tempfile

from msvc_profile_tools import environments


def check(bald, tools, arch, env, work, helper=None):
    env = dict(env, PATH=str(tools) + ";" + env["PATH"], BALD_CACHE=str(work / "cache"))
    env["BALD_C2_DLL"] = str(tools / "c2.dll")
    env["LIB"] = ";".join(str(p.with_name(arch) if p.name.lower() == "arm64" else p)
                          for p in map(Path, env["LIB"].split(";")) if p.name)

    def run(*args, expected=0):
        proc = subprocess.run(args, cwd=work, env=env, capture_output=True, timeout=90)
        if proc.returncode != expected:
            raise RuntimeError(f"{args}: {proc!r}")
        return proc.stdout + proc.stderr

    # Some runner images install the cross compiler without its target CRT.
    crt = any((Path(d) / "libcmt.lib").is_file() for d in env["LIB"].split(";"))
    source = ("int main(void) {return 42;}" if crt else
              "__declspec(dllimport) void __stdcall ExitProcess(unsigned); "
              "void entry(void) {ExitProcess(42);}")
    (work / "main.c").write_text(source)
    run(tools / "cl.exe", "/nologo", "/c", "/O2", "/GL", "/GS-", "/Z7", "main.c")
    image = work / "app.exe"
    driver = [bald, "--flavor", "lld-link", "/time", "/out:app.exe", "main.obj"]
    if not crt:
        driver.extend(["/nodefaultlib", "/entry:entry", "/subsystem:console", "kernel32.lib"])
    print("Using", "target CRT" if crt else "CRT-free entry", flush=True)
    def execute():
        # Windows on Arm can retain a handle to a recently emulated image.
        copy = work / f"run-{len(list(work.glob('run-*.exe')))}.exe"
        shutil.copyfile(image, copy)
        run(copy, expected=42)

    if crt and (tools / "pgomgr.exe").is_file():
        runtime = tools.parents[2] / "bin" / ("Hostx86" if arch == "x86" else "Hostx64") / arch / "pgort140.dll"
        print("Target runtime", runtime, flush=True)
        if runtime.is_file():
            shutil.copy(runtime, work)
        run(*driver, "/ltcg", "/genprofile")
        execute()
        if not list(work.glob("*.pgc")):
            raise RuntimeError("missing cross-target counts")
        for _ in range(2):
            log = run(*driver, "/ltcg", "/useprofile")
            execute()
        if b"pe-c2-replay:" not in log:
            raise RuntimeError(f"expected cross-target PGO reuse: {log!r}")
        print("Verified cross-target PGO", arch, flush=True)
    if helper:
        log = run(*driver, "--msvc-c2=" + str(helper), "/ltcg")
        if b"pe-c2-helper:" not in log:
            raise RuntimeError("pinned worker did not run")
        execute()
    for flags in (["/ltcg"], ["/ltcg:incremental", "/debug"], ["/ltcg:off"]):
        for _ in range(2):
            image.unlink(missing_ok=True)
            log = run(*driver, *flags)
            data = image.read_bytes()
            header = int.from_bytes(data[60:64], "little") + 4
            if data[header:header+2] != {"x86": b"\x4c\x01", "x64": b"\x64\x86"}[arch]:
                raise RuntimeError("unexpected PE machine")
            execute()
        if flags[0] != "/ltcg:off" and b"pe-c2-replay:" not in log:
            raise RuntimeError(f"no {arch} compiler reuse: {log!r}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bald", type=Path)
    parser.add_argument("--validate", type=Path)
    args = parser.parse_args()
    bald = args.bald.resolve()
    if args.validate:
        tools = Path(shutil.which("cl.exe")).parent
        if tools.parent.name.lower() != "hostarm64" or tools.name.lower() not in ("x64", "x86"):
            parser.error("select Hostarm64 with an Intel target")
        with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as directory:
            check(bald, tools, tools.name.lower(), os.environ.copy(), Path(directory), args.validate.resolve())
        return
    import runpy
    for minor in (42, 43):
        with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as directory:
            tools = Path(directory) / "bin/Hostarm64/x64"
            runpy.run_path("scripts/ci/msvc-ltcg-tools.py")["stage"](tools, f"arm64-x64-14.{minor}")
            env = dict(os.environ, VCTOOLSINSTALLDIR=str(tools.parent.parent.parent))
            check(bald, tools, "x64", env, Path(directory))
            print("Verified archived Hostarm64 x64", minor, flush=True)
    tested = set()
    for root, host, native, env in environments():
        if host != "arm64" or not root.name.startswith(("14.44.", "14.52.")):
            continue
        for arch in ("x64", "x86"):
            tools = native.with_name(arch)
            if not (tools / "c2.dll").exists() or (arch == "x86" and root.name.startswith("14.44.")):
                continue
            print("Testing native ARM64 to", arch, root.name, flush=True)
            with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as directory:
                check(bald, tools, arch, env, Path(directory))
            tested.add(arch)
    if tested != {"x64", "x86"}:
        raise RuntimeError(f"expected both Intel architectures, tested {tested}")


if __name__ == "__main__":
    main()
