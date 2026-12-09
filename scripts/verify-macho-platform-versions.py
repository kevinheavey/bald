"""Check deployment targets, selected input slices and output architectures in Mach-O links."""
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


def drivers(bald, work):
    named = work / ("ld64.lld" + EXE)
    if os.name == "nt":
        shutil.copy2(bald, named)
    else:
        named.symlink_to(bald)
    return (([reference_lld("ld64.lld")], True), ([named, "--no-fork"], False), ([bald, "--no-fork"], False))


def survey(commands, work):
    count = 0
    rejected = 0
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
                    for command, _ in commands:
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
            for command, llvm in commands:
                out = work / "rejected"
                out.unlink(missing_ok=True)
                args = [*command, "-arch", arch, "-dylib", *flags, objects["macos"], "-o", out]
                status = subprocess.run(args, capture_output=True, text=True, timeout=20)
                # LLD collects all platform IDs before validation. Bald reports the first incompatible pair.
                expected = ("at most twice" if len(platforms) == 3 and llvm
                            else "only for macos and mac-catalyst")
                if status.returncode <= 0 or expected not in status.stderr or out.exists():
                    raise ValueError((args, status.returncode, status.stderr, expected))
                rejected += 1
    return count, rejected


def architecture_survey(commands, work):
    # Give each slice a unique defined symbol so that a correct CPU header by
    # itself cannot hide selection of an object from the wrong slice.
    arches = {"x86_64": (0x01000007, 3), "x86_64h": (0x01000007, 8),
              "arm64": (0x0100000c, 0), "arm64e": (0x0100000c, 2)}
    baseline = {"x86_64": "x86_64", "x86_64h": "x86_64", "arm64": "arm64", "arm64e": "arm64"}
    for arch in arches:
        subprocess.run(["clang", "-target", arch + "-apple-macos13", "-x", "c", "-c", "-", "-o", work / (arch + ".o")],
                       input=f"int anchor; int variant_{arch};", text=True, check=True)
        subprocess.run(["llvm-ar", "rcs", work / (arch + ".a"), work / (arch + ".o")], check=True)
    count = 0
    for available in [tuple(arches), ("arm64", "x86_64")]:
        for suffix in (".o", ".a"):
            fat = work / "universal"
            subprocess.run(["llvm-lipo", "-create", *(work / (arch + suffix) for arch in available), "-output", fat], check=True)
            for first, last in product(arches, repeat=2):
                for command, llvm in commands:
                    out = work / "selected"
                    out.unlink(missing_ok=True)
                    args = [*command, "-dylib", "-platform_version", "macos", "13", "14",
                            "-arch", first, "-u", "_anchor", fat, "-arch", last, "-o", out]
                    subprocess.run(args, check=True, capture_output=True, text=True, timeout=20)
                    # LLVM chooses the baseline in these files even for a specialized -arch.
                    # Bald retains the explicit output subtype when only a baseline input exists.
                    target = baseline[last] if llvm else last
                    member = target if target in available else baseline[last]
                    cpu, subtype = struct.unpack_from("<II", out.read_bytes(), 4)
                    names = subprocess.check_output(["llvm-nm", "--defined-only", out], text=True).split()
                    selected = [name for name in names if name.startswith("_variant_")]
                    if (cpu, subtype & 0x00ffffff) != arches[target] or selected != ["_variant_" + member]:
                        raise ValueError((args, cpu, subtype, selected, target, member))
                    count += 1
    return count


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        commands = drivers(args.linker.resolve(strict=True), work)
        images, errors = survey(commands, work)
        selections = architecture_survey(commands, work)
        print(f"Verified {images} Mach-O deployment targets, {errors} rejected links and {selections} architecture selections.")
