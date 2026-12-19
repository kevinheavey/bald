"""Reuse Windows Cargo builds without carrying obsolete libraries and test binaries."""

from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from typing import TextIO


def _hash_entry(path: Path) -> bytes:
    if path.is_dir():
        return b"d"
    with path.open("rb") as f:
        return b"f" + hashlib.file_digest(f, "sha256").digest()


def prepare_sdk(profile: Path, sdk: Path) -> None:
    # Match bald-lto-build-lib's runtime lookup. MSYS2 installs libLTO.dll
    # on ARM64 and recreates the watched include and lib directories, even
    # when the installed packages and all their contents are identical.
    bindir = sdk / "bin"
    runtimes = [path for path in (bindir / "LTO.dll", bindir / "libLTO.dll") if path.is_file()]
    if not runtimes:
        raise FileNotFoundError(f"No LLVM LTO runtime in {bindir}")
    watched = runtimes.copy()
    for directory in (sdk / "include", sdk / "lib"):
        watched.append(directory)
        watched.extend(sorted(directory.rglob("*")))
    tools = [bindir / name for name in ("llvm-config.exe", "clang++.exe", "lld-link.exe")]
    for pattern in ("LLVM*.dll", "libLLVM*.dll", "libclang*.dll"):
        tools.extend(sorted(bindir.glob(pattern)))
    entries = watched + tools
    with ThreadPoolExecutor(max_workers=min(4, os.cpu_count() or 4)) as pool:
        hashes = list(pool.map(_hash_entry, entries))
    digest = hashlib.sha256()
    for path, entry_hash in zip(entries, hashes, strict=True):
        digest.update(path.relative_to(sdk).as_posix().encode() + b"\0")
        digest.update(entry_hash)

    stamp = profile / "llvm-sdk.sha256"
    stamp.parent.mkdir(parents=True, exist_ok=True)
    if stamp.exists() and stamp.read_bytes() == digest.digest():
        # This marker predates the cached build. Cargo also walks the
        # directories, so restore newer entries as well as the roots.
        before = stamp.stat().st_mtime_ns
        for path in watched:
            stat = path.stat()
            if stat.st_mtime_ns > before:
                os.utime(path, ns=(stat.st_atime_ns, before))
        print("LLVM SDK inputs match the previous build")
    else:
        # Even a removed header or a changed tool with an old timestamp
        # must cause the adapter to be rebuilt.
        # The cached build might still watch libLTO.dll if LTO.dll was added.
        for runtime in runtimes:
            os.utime(runtime)
        stamp.write_bytes(digest.digest())
        print("New LLVM SDK inputs, rebuilding the adapter")


def report(profile: Path, messages: Path, output: TextIO) -> None:
    root = profile / "build"
    libraries = set()
    tests = set()
    rebuilt = 0
    fresh = False
    linker = None
    complete = False
    with messages.open(encoding="utf-8-sig") as stream:
        for line in stream:
            message = json.loads(line)
            if message["reason"] == "build-finished":
                complete = message["success"]
            if message["reason"] != "compiler-artifact":
                continue
            if (
                message["target"]["name"] == "bald"
                and message["target"]["kind"] == ["bin"]
                and not message["profile"]["test"]
                and message["executable"]
            ):
                fresh = message["fresh"]
                linker = Path(message["executable"])
            for name in message["filenames"]:
                path = Path(name)
                library = path.suffix == ".rlib"
                if not library and not (message["profile"]["test"] and name == message["executable"]):
                    continue
                # Cargo 1.100 stores each output in <package>/<unit>/out.
                # Keep the full archive if the layout changes.
                if not path.is_relative_to(root) or len(path.relative_to(root).parts) != 4 or path.parent.name != "out":
                    print(f"Unrecognized Cargo output {path}, retaining all units")
                    return
                if library:
                    libraries.add(path.parent.parent)
                    rebuilt += not message["fresh"]
                else:
                    tests.add(path.parent.parent)
    if not complete or not libraries or (profile.name == "ci-test" and not tests):
        print("Incomplete Cargo build inventory, retaining all units")
        return
    print(f"Rebuilt {rebuilt} of {len(libraries)} libraries, {len(tests)} active test executables")
    if profile.name == "release":
        print(f"Release executable fresh: {fresh}")
        if fresh:
            return
        print("refresh=true", file=output)

    # Only exclude recognized units of the suite that owns this snapshot.
    # Leave build scripts, their output directories and unknown units alone.
    obsolete = {p.parent.parent for p in root.glob("*/*/out/*.rlib")} - libraries
    print(f"Omitting {len(obsolete)} obsolete libraries")
    if linker is not None and linker.is_file():
        # Cargo reports target/<profile>/bald.exe, a hard link to the active
        # build output. Keep every binary if Cargo copied it or changed layout.
        binaries = {
            path for path in root.glob(f"bald/*/out/{linker.name}")
            if (path.parent.parent / "fingerprint/bin-bald.json").is_file()
        }
        active = {path for path in binaries if path.samefile(linker)}
        if len(active) == 1:
            print(f"Omitting {len(binaries) - 1} obsolete linker builds")
            obsolete.update(path.parent.parent for path in binaries - active)
    if tests:
        retired = {p.parent.parent for p in root.glob("*/*/fingerprint/test-*.json")} - tests
        print(f"Omitting {len(retired)} obsolete test builds")
        obsolete.update(retired)
        if len(obsolete) >= 1000:
            print("refresh=true", file=output)
    if obsolete:
        exclusions = messages.with_name("exclusions.txt")
        exclusions.write_bytes(b"".join(p.relative_to(profile.parent).as_posix().encode() + b"\n" for p in sorted(obsolete)))
        print("exclude=true", file=output)


def pack(profile: Path, temp: Path) -> None:
    # Use Windows' native bsdtar and an OS pipe. Git Bash's tar and MSYS
    # pipe can take several minutes to stream a workspace to zstd.
    tar = Path(os.environ["SystemRoot"]) / "System32/tar.exe"
    command = [tar, "-cf", "-", "--format", "pax", "-b", "256"]
    if os.environ.get("EXCLUDE") == "true":
        command.extend(["-X", temp / "exclusions.txt"])
    command.extend(["-C", profile.parent, "inputs.json", profile.name])
    # Check both exit codes: zstd can successfully compress a partial archive.
    with subprocess.Popen(command, stdout=subprocess.PIPE) as source:
        with source.stdout:
            subprocess.run(
                ["zstd", "-T0", "-1", "--long=27", "-f", "-o", temp / "windows-build.tar.zst"],
                stdin=source.stdout,
                check=True,
            )
        if source.wait():
            raise subprocess.CalledProcessError(source.returncode, command)


if __name__ == "__main__":
    profile = Path(os.environ["CARGO_BUILD_BUILD_DIR"]) / os.environ["PROFILE"]
    if sys.argv[1] == "prepare":
        prepare_sdk(profile, Path(os.environ["LLVM_CONFIG"]).parent.parent)
    elif sys.argv[1] == "pack":
        pack(profile, Path(os.environ["RUNNER_TEMP"]))
    elif sys.argv[1] == "report":
        with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as output:
            report(profile, Path(os.environ["RUNNER_TEMP"]) / "artifacts.jsonl", output)
    else:
        raise SystemExit("expected prepare, pack or report")
