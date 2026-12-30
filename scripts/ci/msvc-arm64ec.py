"""Link ARM64EC /GL with the EC side of the ARM64 runtime libraries."""
import argparse
from pathlib import Path
import os
import subprocess
import shutil
import tempfile

from msvc_profile_tools import environments


def check(bald, tools, env, work, native, helper=None):
    env = dict(env, PATH=str(tools) + ";" + env["PATH"], BALD_INTERNAL_USER_CACHE=str(work / "cache"))
    env.pop("BALD_CACHE", None)
    env["BALD_C2_DLL"] = str(tools / "c2.dll")
    env["LIB"] = ";".join(str(p.with_name("arm64") if p.name.lower() == "x64" else p)
                          for p in map(Path, env["LIB"].split(";")) if p.name)

    def run(*args, expected=0):
        result = subprocess.run(args, cwd=work, env=env, capture_output=True, timeout=90)
        log = result.stdout + result.stderr
        if result.returncode != expected:
            raise RuntimeError(f"{args} exited {result.returncode}: {log!r}")
        return log

    source = work / "main.c"
    source.write_text("int main(void) { return 42; }")
    run(tools / "cl.exe", "/nologo", "/arm64EC", "/GL", "/O2", "/c", "main.c")
    if (work / "main.obj").read_bytes()[:8] != bytes.fromhex("0000ffff010041a6"):
        raise RuntimeError("expected ARM64EC IR")
    exe = work / "app.exe"
    common = ["/nologo", "/machine:arm64ec", "/subsystem:console", "/out:app.exe", "main.obj"]
    driver = [bald, "--flavor", "lld-link", *common, "/time"]
    run(tools / "link.exe", *common, "/ltcg")
    if native:
        run(exe, expected=42)

    def link(*flags):
        exe.unlink()
        log = run(*driver, *flags)
        image = exe.read_bytes()
        at = int.from_bytes(image[60:64], "little")
        if image[at:at+6] != b"PE\0\0\x64\x86":
            raise RuntimeError("missing x64-compatible ARM64EC image")
        if native:
            run(exe, expected=42)
        return log

    if helper:
        # Even for a built-in compiler, require the exact pinned worker to link.
        log = link("/ltcg", "--msvc-c2=" + str(helper))
        if b"pe-c2-helper:" not in log:
            raise RuntimeError(f"pinned worker did not run: {log!r}")
        link("/ltcg", "--msvc-c2=" + str(helper), "/genprofile", "/pgd:helper.pgd")
        if native:
            link("/ltcg", "--msvc-c2=" + str(helper), "/useprofile", "/pgd:helper.pgd")
    link("/ltcg")
    link("/ltcg:off")
    link("/ltcg", "--msvc-ltcg=" + str(tools / "link.exe"))
    for _ in range(2):
        log = link("/ltcg:incremental", "/debug", "/ltcgout:app.iobj")
    # A separately pinned patch can reuse after worker-side selection.
    warm = b"Bald reused the unchanged MSVC LTCG object" if helper else b"pe-c2-replay:"
    if warm not in log or (not helper and b"pe-c2-stage:" in log):
        raise RuntimeError(f"expected ARM64EC replay: {log!r}")
    link("/ltcg", "/genprofile")
    if native:
        link("/ltcg", "/useprofile")
        log = link("/ltcg", "/useprofile")
        if warm not in log:
            raise RuntimeError(f"expected ARM64EC profile replay: {log!r}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bald", type=Path)
    parser.add_argument("--validate", type=Path, help="validate this pinned worker with the active ARM64 tools")
    parser.add_argument("--older", action="store_true", help="also stage MSVC 14.40 through 14.43 on x64")
    args = parser.parse_args()
    bald = args.bald.resolve()
    if args.validate:
        tools = Path(shutil.which("cl.exe")).parent
        if tools.name.lower() != "arm64":
            parser.error("select an ARM64 Native Tools environment")
        native = tools.parent.name.lower() == "hostarm64"
        with tempfile.TemporaryDirectory() as directory:
            check(bald, tools, os.environ.copy(), Path(directory), native, args.validate.resolve())
        return
    tested = []
    for root, arch, tools, env in environments():
        if arch == "x86" or not root.name.startswith(("14.44.", "14.52.")):
            continue
        arm = tools.with_name("arm64")
        if not (arm / "c2.dll").is_file():
            continue
        print("Testing ARM64EC", root.name, arm.parent.name, flush=True)
        with tempfile.TemporaryDirectory() as directory:
            check(bald, arm, env, Path(directory), arch == "arm64")
        tested.append(root.name)
    if args.older:
        import runpy
        stage = runpy.run_path(str(Path(__file__).with_name("msvc-ltcg-tools.py")))["stage"]
        for minor in (40, 41, 42, 43):
            # MSVC can keep a telemetry DLL loaded until the runner exits.
            with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as directory:
                tools = Path(directory) / "tools"
                stage(tools, f"arm64-14.{minor}")
                work = Path(directory) / "work"
                work.mkdir()
                check(bald, tools, os.environ.copy(), work, False)
                print("Verified ARM64EC with Hostx64 14." + str(minor), flush=True)
    if not tested:
        raise RuntimeError("missing ARM64EC compiler")


if __name__ == "__main__":
    main()
