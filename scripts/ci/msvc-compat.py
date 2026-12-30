"""Test installed host/target pairs, including those without a matching CRT.

Only validate an unlisted compiler in a disposable copy of the worker directory.
Never change the built-in pins or the binaries used by the other CI tests.
"""
from pathlib import Path
import os
import shutil
import struct
import subprocess
import sys
import tempfile


def read_image(image):
    data = image.read_bytes()
    pe = struct.unpack_from("<I", data, 60)[0]
    if data[pe:pe + 4] != b"PE\0\0" or not struct.unpack_from("<I", data, pe + 40)[0]:
        raise RuntimeError(f"missing PE entry point in {image}")
    return struct.unpack_from("<H", data, pe + 4)[0]


def check(bald, root, tools, native, work):
    arch = tools.name.lower()
    machine = {"x64": 0x8664, "x86": 0x14c, "arm64": 0xaa64}[arch]
    pinned = Path(os.environ["VCToolsInstallDir"])
    env = dict(os.environ, VCTOOLSINSTALLDIR=str(root) + os.sep, VCTOOLSVERSION=root.name,
               BALD_C2_DLL=str(tools / "c2.dll"), BALD_CACHE="0", VSLANG="1033")
    for key in ("PATH", "LIB", "INCLUDE"):
        dirs = []
        for entry in env[key].split(";"):
            if not entry:
                continue
            path = Path(entry)
            if path.is_relative_to(pinned):
                path = root / path.relative_to(pinned)
            if key == "LIB" and path.name.lower() == native:
                path = path.with_name(arch)
            dirs.append(str(path))
        env[key] = ";".join(dirs)
    env["PATH"] = str(tools) + ";" + env["PATH"]
    version = subprocess.check_output([
        "pwsh", "-NoProfile", "-Command", "(Get-Item -LiteralPath $env:BALD_C2_DLL).VersionInfo.FileVersionRaw.ToString()"
    ], env=env, text=True).strip()
    print("Checking", tools, version, flush=True)

    def run(*args, expected=0, candidate=False):
        proc = subprocess.run(args, cwd=work, env=env, capture_output=True, timeout=120)
        log = proc.stdout + proc.stderr
        if proc.returncode != expected:
            if candidate and b"validate-msvc-c2.ps1" in log:
                return False
            raise RuntimeError(f"{args} exited {proc.returncode}: {log[-1600:]!r}")
        return True

    # Returning from a raw entry point can report zero under emulation.
    (work / "start.c").write_text("__declspec(dllimport) void __stdcall ExitProcess(unsigned); "
                                 "void start(void) {ExitProcess(42);}")
    run(tools / "cl.exe", "/nologo", "/c", "/GL", "/GS-", "/Zl", "/Z7", "/O2", "start.c")
    flags = ["/entry:start", "/nodefaultlib", "/subsystem:console", "/machine:" + arch, "start.obj", "kernel32.lib"]
    for mode in ("/ltcg", "/ltcg:incremental"):
        for vendor in (True, False):
            name = ("vendor" if vendor else "test") + ("-inc" if mode.endswith("incremental") else "")
            args = [*flags, mode, "/out:" + name + ".exe"]
            if mode.endswith("incremental"):
                args.append("/ltcgout:" + name + ".iobj")
            if vendor:
                run(tools / "link.exe", *args)
            elif not run(bald, "--flavor", "lld-link", *args, candidate=True):
                print(f"::notice::Validating unlisted {tools.parent.name}/{arch} C2 {version}")
                isolated = work / "bald-pe.exe"
                shutil.copyfile(bald, isolated)
                subprocess.run(["pwsh", "-NoProfile", "-File", "scripts/validate-msvc-c2.ps1", "-Bald", isolated],
                               env=env, check=True, timeout=900)
                bald = isolated
                run(bald, "--flavor", "lld-link", *args)
            image = work / (name + ".exe")
            if read_image(image) != machine:
                raise RuntimeError(f"wrong machine in {image}")
            if native == "arm64" or arch != "arm64":
                run(image, expected=42)
            if mode.endswith("incremental"):
                data = (work / (name + ".ipdb")).read_bytes()
                magic, fmt = struct.unpack_from("<II", data)
                if magic != 0x7f512e48:
                    raise RuntimeError("invalid incremental database")
                descriptors = [struct.unpack_from("<II", data, pos) for pos in range(48, 80, 8)]
                print("IPDB", version, arch, name, hex(fmt), descriptors, flush=True)
    print("Verified", tools.parent.name, arch, version, flush=True)


def main():
    bald = Path(sys.argv[1]).resolve()
    native = os.environ["VSCMD_ARG_TGT_ARCH"].lower()
    pinned = Path(os.environ["VCToolsInstallDir"])
    host = Path(shutil.which("cl.exe")).parent.parent.name
    tested = set()
    failures = []
    for root in sorted(pinned.parent.iterdir()):
        for arch in ("x64", "x86", "arm64"):
            tools = root / "bin" / host / arch
            if not all((tools / name).is_file() for name in ("cl.exe", "c2.dll", "link.exe")):
                continue
            try:
                with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as tmp:
                    check(bald, root, tools, native, Path(tmp))
                tested.add((root, arch))
            except (OSError, RuntimeError, subprocess.SubprocessError) as error:
                failures.append((tools, str(error)))
                print(f"::error::{tools} {error}", flush=True)
    if failures or (pinned, native) not in tested:
        raise RuntimeError(f"compiler inventory failed: {failures}")


if __name__ == "__main__":
    main()
