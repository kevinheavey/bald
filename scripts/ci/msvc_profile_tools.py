"""Select complete MSVC toolsets for the PGO integration tests."""
import os
from pathlib import Path
import shutil


def toolsets(pinned, host, native):
    architectures = [native, "x86"] if native == "x64" else [native]
    for arch in architectures:
        yield pinned, arch
    # Also test each complete installation alongside the pinned toolset.
    for root in sorted(pinned.parent.iterdir()):
        if root == pinned or not (root / "include/vector").is_file():
            continue
        for arch in architectures:
            tools = root / "bin" / host / arch
            lib = root / "lib" / arch
            runtime = root / "bin" / "Hostx86" / arch if arch == "x86" else tools
            if (all((tools / name).is_file() for name in ("cl.exe", "link.exe", "c2.dll", "pgomgr.exe"))
                    and (lib / "libcmt.lib").is_file() and (lib / "pgort.lib").is_file()
                    and (runtime / "pgort140.dll").is_file()):
                yield root, arch


def environments():
    pinned = Path(os.environ["VCToolsInstallDir"])
    native = os.environ["VSCMD_ARG_TGT_ARCH"]
    host = Path(shutil.which("cl.exe")).parent.parent.name
    for root, arch in toolsets(pinned, host, native):
        tools = root / "bin" / host / arch
        env = os.environ.copy()
        env["VCToolsInstallDir"] = str(root) + os.sep
        env["VCToolsVersion"] = root.name
        for key in ("PATH", "LIB", "INCLUDE"):
            env[key] = ";".join(str(root / path.relative_to(pinned)) if path.is_relative_to(pinned) else str(path)
                                for path in map(Path, env[key].split(";")) if str(path) != ".")
        env["PATH"] = str(tools) + ";" + env["PATH"]
        if arch == "x86":
            env["LIB"] = ";".join(str(Path(p).with_name(arch)) if Path(p).name.lower() == "x64" else p
                                  for p in env["LIB"].split(";"))
        yield root, arch, tools, env
