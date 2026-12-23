#!/usr/bin/env python3
"""Tools to build and run ARM64 Windows programs on x86-64 Linux.

Ubuntu has no ARM64 MinGW, and its ARM64 Wine cannot call functions with
variable arguments. So this fetches a pinned LLVM-MinGW and Debian's ARM64 Wine,
which runs under QEMU's user mode. Both are kept in the target directory.

To set them up and run a program:

  python3 scripts/arm64_windows.py PROGRAM.exe [ARGUMENT ...]
"""
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
LLVM_MINGW = ("https://github.com/mstorsjo/llvm-mingw/releases/download/20251216/"
              "llvm-mingw-20251216-ucrt-ubuntu-22.04-x86_64.tar.xz",
              "db561734a05eb4a0695d5e901aadd6c1cda74bba4c9e102b677f81c6fd59849a")
DEBIAN = "https://snapshot.debian.org/archive/debian/20250901T000000Z/pool/main/"
# A console program needs no other package.
WINE = [(DEBIAN + "w/wine/libwine_10.0~repack-6_arm64.deb",
         "91ad3178ec42932060a02b2735d40e4b7507704995e091aab2d96679178569f2"),
        (DEBIAN + "w/wine/wine64_10.0~repack-6_arm64.deb",
         "b292ec1c66b4ec10f3038e712d00f30d251765986ffda6ba294ebb41467dde02"),
        (DEBIAN + "g/glibc/libc6_2.41-12_arm64.deb",
         "a301d59205ca21fb1c35c33d563e76a3d1d5398157f10a0edcb89dd649a0f59f"),
        # Threads need it to exit.
        (DEBIAN + "g/gcc-14/libgcc-s1_14.2.0-19_arm64.deb",
         "1108bc87879833d6d9a145f22a4a15cddb34e065b4b5f4b97bee586adbac2851")]


QEMU = shutil.which("qemu-aarch64-static") or shutil.which("qemu-aarch64")


def fetch(pin, path):
    url, digest = pin
    subprocess.run(["curl", "-sSfL", "--retry", "5", "--retry-all-errors", "-o", path, url], check=True)
    with path.open("rb") as file:
        found = hashlib.file_digest(file, "sha256").hexdigest()
    if found != digest:
        raise SystemExit(f"{url} has SHA-256 {found}, not {digest}")
    return path


def once(name, pins, build):
    """A directory that `build` fills from the downloads. The name of the
    directory depends on what goes in, so that a changed pin makes another."""
    key = hashlib.sha256(repr((pins, Path(__file__).read_text())).encode()).hexdigest()[:16]
    target = Path(os.path.abspath(os.environ.get("CARGO_TARGET_DIR") or ROOT / "target"))
    directory = target / "arm64-windows" / f"{name}-{key}"
    if not directory.is_dir():
        directory.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=directory.parent, prefix=".staging-") as temporary:
            root = Path(temporary, "root")
            root.mkdir()
            with ThreadPoolExecutor() as pool:
                files = list(pool.map(fetch, pins, [Path(temporary, str(i)) for i in range(len(pins))]))
            build(files, root, directory)
            try:
                root.rename(directory)
            except OSError:
                # Another process was faster.
                if not directory.is_dir():
                    raise
    return directory


def llvm_mingw():
    """The directory of LLVM-MinGW's commands."""
    def build(files, root, _):
        subprocess.run(["tar", "-xJf", files[0], "-C", root, "--strip-components=1", "--exclude=*/share/*"], check=True)
    return once("llvm-mingw", [LLVM_MINGW], build) / "bin"


def script(path, *lines):
    path.write_text("\n".join(["#!/bin/sh", *lines, ""]))
    path.chmod(0o755)


def wine():
    """A directory with `wine`, `wineboot` and `wineserver` for ARM64."""
    if not QEMU:
        raise SystemExit("missing qemu-aarch64-static, which is in the package qemu-user-static")

    def build(files, root, home):
        for file in files:
            data = subprocess.Popen(["dpkg-deb", "--fsys-tarfile", file], stdout=subprocess.PIPE)
            # Wine has DLLs for three more machines.
            subprocess.run(["tar", "-x", "-C", root, "--exclude=*86*-windows*", "--exclude=./usr/share/doc/*"],
                           stdin=data.stdout, check=True)
            if data.wait():
                raise SystemExit(f"cannot unpack {file}")
        if not (root / "lib").exists():
            (root / "lib").symlink_to("usr/lib")
        # Wine 10 cannot unwind through signed return addresses, so the processor must not have them.
        run = f'exec "$BALD_QEMU_AARCH64" -cpu cortex-a72 -L {home}'
        programs = home / "usr/lib/wine"
        # Wine starts each program through its preloader if there is one.
        script(root / "usr/lib/wine/wine64-preloader", f'{run} "$@"')
        script(root / "usr/lib/wine/wineserver", f'{run} {programs}/wineserver64 "$@"')
        (root / "commands").mkdir()
        settings = f"export WINELOADER={programs}/wine64 WINESERVER={programs}/wineserver"
        script(root / "commands/wine", settings, f'{run} {programs}/wine64 "$@"')
        script(root / "commands/wineboot", settings, f'{run} {programs}/wine64 wineboot "$@"')
        script(root / "commands/wineserver", f'exec {programs}/wineserver "$@"')

    return once("wine", WINE, build) / "commands"


@contextmanager
def running(prefix, arm64=True):
    """Start a private Wine in a new directory and stop it at the end. Gives the
    environment for `wine` commands. Without `arm64` it is the system's Wine."""
    # Leave out the parts that ask for downloads. Explorer would wait for a display.
    leave = "mscoree,mshtml,winemenubuilder.exe" + (",explorer.exe=" if arm64 else "=")
    env = {**os.environ, "WINEPREFIX": str(prefix), "WINEDEBUG": "-all", "WINEDLLOVERRIDES": leave}
    env.pop("DISPLAY", None)
    if arm64:
        env["PATH"] = f"{wine()}{os.pathsep}{env['PATH']}"
        env["BALD_QEMU_AARCH64"] = QEMU
    quiet = {"stdout": subprocess.DEVNULL, "stderr": subprocess.DEVNULL}
    try:
        # QEMU can deadlock while a service starts. Starting takes ten seconds otherwise.
        for last in (False, False, True) if arm64 else (True,):
            Path(prefix).mkdir()
            try:
                # On its own the server stops when no program has run for a while, and one that starts just then fails.
                subprocess.run(["wineserver", "-p"], env=env, check=True, timeout=60, **quiet)
                subprocess.run(["wineboot", "-i"], env=env, check=True, timeout=300 if last else 90, **quiet)
                break
            except subprocess.TimeoutExpired:
                if last:
                    raise
                subprocess.run(["wineserver", "-k"], env=env, **quiet)
                shutil.rmtree(prefix, ignore_errors=True)
        yield env
    finally:
        subprocess.run(["wineserver", "-k"], env=env, **quiet)
        subprocess.run(["wineserver", "-w"], env=env, timeout=60, **quiet)


def main():
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory(prefix="wine-arm64-") as prefix, running(prefix) as env:
        status = subprocess.run(["wine", *sys.argv[1:]], env=env).returncode
    sys.exit(status)


if __name__ == "__main__":
    main()
