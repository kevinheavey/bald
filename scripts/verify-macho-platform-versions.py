"""Check per-platform deployment-target precedence in actual Mach-O load commands."""
import argparse
from itertools import product
from pathlib import Path
import os
import shutil
import struct
import subprocess
import tempfile

from reference_lld import EXE, reference_lld

# Distinct minimum OS and SDK values expose accidental overwrites of either field.
REQUESTS = (("macos", "12.1", "13.2.3"), ("macos", "13.2", "14.1"),
            ("mac-catalyst", "14.0", "15.3.2"), ("mac-catalyst", "15.2.1", "16.1"))


def packed(version):
    major, minor, patch = (list(map(int, version.split("."))) + [0, 0])[:3]
    return (major << 16) | (minor << 8) | patch


def versions(image):
    data = image.read_bytes()
    magic, = struct.unpack_from("<I", data)
    if magic != 0xfeedfacf:
        raise ValueError("expected a 64-bit little-endian Mach-O image")
    count, length = struct.unpack_from("<II", data, 16)
    start = 32
    result = []
    for _ in range(count):
        kind, size = struct.unpack_from("<II", data, start)
        if size < 8 or start + size > 32 + length:
            raise ValueError("invalid load command")
        if kind == 0x32:
            result.append(struct.unpack_from("<III", data, start + 8))
        start += size
    if start != 32 + length:
        raise ValueError("load commands do not cover sizeofcmds")
    return result


def survey(bald, work):
    count = 0
    rejected = 0
    named = work / ("ld64.lld" + EXE)
    if os.name == "nt":
        shutil.copy2(bald, named)
    else:
        named.symlink_to(bald)
    for arch in ("arm64", "x86_64"):
        objects = {}
        for platform, target in [("macos", "macos11"), ("mac-catalyst", "ios14-macabi")]:
            obj = work / f"{arch}-{platform}.o"
            subprocess.run(["clang", "-target", f"{arch}-apple-{target}", "-x", "c", "-c", "-", "-o", obj],
                           input=b"int data;", check=True)
            objects[platform] = obj
        for length in (1, 2, 3):
            for history in product(REQUESTS, repeat=length):
                last = {platform: (packed(minos), packed(sdk)) for platform, minos, sdk in history}
                expected = [(identifier, *last[p]) for p, identifier in [("macos", 1), ("mac-catalyst", 6)] if p in last]
                obj = objects["macos" if "macos" in last else "mac-catalyst"]
                flags = [word for request in history for word in ("-platform_version", *request)]
                for mode in ("-dylib", "-bundle"):
                    for command in ([reference_lld("ld64.lld")], [named, "--no-fork"], [bald, "--no-fork"]):
                        out = work / "linked"
                        out.unlink(missing_ok=True)
                        args = [*command, "-arch", arch, mode, *flags, obj, "-o", out]
                        status = subprocess.run(args, capture_output=True, text=True, timeout=20)
                        if status.returncode or versions(out) != expected:
                            raise ValueError((args, status.returncode, status.stderr,
                                              versions(out) if out.exists() else None, expected))
                        count += 1
        for platforms in [("macos", "ios"), ("ios", "macos"), ("mac-catalyst", "ios"),
                          ("macos", "mac-catalyst", "ios"), ("ios", "macos", "mac-catalyst")]:
            flags = [word for platform in platforms for word in ("-platform_version", platform, "14", "15")]
            for command in ([reference_lld("ld64.lld")], [named, "--no-fork"], [bald, "--no-fork"]):
                out = work / "rejected"
                out.unlink(missing_ok=True)
                args = [*command, "-arch", arch, "-dylib", *flags, objects["macos"], "-o", out]
                status = subprocess.run(args, capture_output=True, text=True, timeout=20)
                # LLD collects all platform IDs before validation. Bald reports the first incompatible pair.
                expected = ("at most twice" if len(platforms) == 3 and len(command) == 1
                            else "only for macos and mac-catalyst")
                if status.returncode <= 0 or expected not in status.stderr or out.exists():
                    raise ValueError((args, status.returncode, status.stderr, expected))
                rejected += 1
    return count, rejected


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        images, errors = survey(args.linker.resolve(strict=True), Path(directory))
        print(f"Verified {images} Mach-O images and {errors} rejected links.")
