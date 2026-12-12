"""Keep the Windows release build reusable without carrying old Cargo units."""

import hashlib
import json
import os
from pathlib import Path
import sys
from typing import TextIO


def prepare_sdk(build: Path, sdk: Path) -> None:
    # bald-lto-built watches these two directory trees and LTO.dll. The
    # Windows SDK setup recreates lib/clang on every runner. Only restore
    # timestamps after comparing the whole SDK input set, including tools.
    runtime = sdk / "bin/LTO.dll"
    watched = [runtime]
    for directory in (sdk / "include", sdk / "lib"):
        watched.append(directory)
        watched.extend(sorted(directory.rglob("*")))
    tools = [sdk / "bin" / name for name in ("llvm-config.exe", "clang++.exe", "lld-link.exe")]
    tools.extend(sorted((sdk / "bin").glob("LLVM*.dll")))
    digest = hashlib.sha256()
    for path in watched + tools:
        digest.update(path.relative_to(sdk).as_posix().encode() + b"\0")
        if path.is_dir():
            digest.update(b"d")
        else:
            with path.open("rb") as f:
                digest.update(b"f" + hashlib.file_digest(f, "sha256").digest())

    stamp = build / "release/llvm-sdk.sha256"
    stamp.parent.mkdir(parents=True, exist_ok=True)
    if stamp.exists() and stamp.read_bytes() == digest.digest():
        # This marker predates the cached build. Cargo also walks the
        # directories, so restore newer entries as well as the roots.
        before = stamp.stat().st_mtime_ns
        for path in watched:
            stat = path.stat()
            if stat.st_mtime_ns > before:
                os.utime(path, ns=(stat.st_atime_ns, before))
        print("LLVM SDK inputs match the previous production build")
    else:
        # Even a removed header or a changed tool with an old timestamp
        # must cause the adapter to be rebuilt.
        os.utime(runtime)
        stamp.write_bytes(digest.digest())
        print("New LLVM SDK inputs, rebuilding the adapter")


def report(build: Path, messages: Path, output: TextIO) -> None:
    root = build / "release/build"
    active = set()
    rebuilt = 0
    fresh = False
    with messages.open(encoding="utf-8") as stream:
        for line in stream:
            message = json.loads(line)
            if message["reason"] != "compiler-artifact":
                continue
            if message["target"]["name"] == "bald" and message["target"]["kind"] == ["bin"]:
                fresh = message["fresh"]
            for name in message["filenames"]:
                path = Path(name)
                if path.suffix != ".rlib":
                    continue
                # Cargo 1.100 stores libraries in <package>/<unit>/out.
                # Retain everything if Cargo ever changes this layout.
                if not path.is_relative_to(root) or len(path.relative_to(root).parts) != 4 or path.parent.name != "out":
                    return
                active.add(path.parent.parent)
                rebuilt += not message["fresh"]
    print(f"Rebuilt {rebuilt} of {len(active)} libraries, release executable fresh: {fresh}")
    if fresh:
        return
    print("refresh=true", file=output)
    if active:
        obsolete = {p.parent.parent for p in root.glob("*/*/out/*.rlib")} - active
        print(f"Omitting {len(obsolete)} obsolete release libraries")
        exclusions = messages.with_name("exclusions.txt")
        exclusions.write_bytes(b"".join(p.relative_to(build).as_posix().encode() + b"\n" for p in sorted(obsolete)))
        print("exclude=true", file=output)


if __name__ == "__main__":
    build = Path(os.environ["CARGO_BUILD_BUILD_DIR"])
    if sys.argv[1] == "prepare":
        prepare_sdk(build, Path(os.environ["LLVM_CONFIG"]).parent.parent)
    else:
        with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as output:
            report(build, Path(os.environ["RUNNER_TEMP"]) / "release-artifacts.jsonl", output)
