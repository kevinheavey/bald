"""Check joined PE library names against the member selected in the linked image."""

import argparse
from itertools import product
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

from reference_lld import reference_lld


NAMES = ("arge-address-aware", "eading-underscore", "to-library=provider",
         "to-sample-profile", "foo=bar", ":exact.a")


def assemble(work, bits, path, text):
    target = "i686" if bits == 32 else "x86_64"
    subprocess.run(["clang", "--target=" + target + "-windows-msvc", "-x", "assembler", "-c", "-", "-o", path],
                   cwd=work, text=True, input=".text\n" + text, check=True)


def fixtures(work, bits):
    picked = "_picked" if bits == 32 else "picked"
    assemble(work, bits, "root.o", ".globl root\nroot: jmp " + picked)
    for group, directory in enumerate(("first", "second")):
        for index, library in enumerate(NAMES):
            tag = 100 * (group + 1) + index
            assemble(work, bits, "provider.o", f".globl {picked}\n{picked}: movl ${tag}, %eax\nret")
            filename = library[1:] if library.startswith(":") else "lib" + library + ".a"
            archive = work / directory / filename
            archive.unlink(missing_ok=True)
            subprocess.run(["llvm-ar", "rcs", archive, "provider.o"], cwd=work, check=True)


def entry_marker(image):
    data = image.read_bytes()
    pe = struct.unpack_from("<I", data, 0x3c)[0]
    if data[pe:pe + 4] != b"PE\0\0":
        raise ValueError("missing PE header")
    count = struct.unpack_from("<H", data, pe + 6)[0]
    size, characteristics = struct.unpack_from("<HH", data, pe + 20)
    entry = struct.unpack_from("<I", data, pe + 40)[0]
    for i in range(count):
        address, raw_size, offset = struct.unpack_from("<III", data, pe + 24 + size + 40 * i + 12)
        if address <= entry and entry + 6 <= address + raw_size:
            at = offset + entry - address
            if data[at] == 0xb8 and data[at + 5] == 0xc3:
                return struct.unpack_from("<I", data, at + 1)[0], bool(characteristics & 0x20)
    raise ValueError("entry did not identify a marker function")


def outcome(driver, work, flags, missing=None):
    image = work / "out.exe"
    image.unlink(missing_ok=True)
    proc = subprocess.run([*driver, *flags, "-o", image.name], cwd=work, capture_output=True, text=True, timeout=20)
    if missing:
        if proc.returncode <= 0 or image.exists() or missing not in proc.stderr:
            raise ValueError((driver, flags, proc.returncode, proc.stderr))
        return None
    if proc.returncode or proc.stderr:
        raise ValueError((driver, flags, proc.returncode, proc.stderr))
    return entry_marker(image)


def survey(linker, bfd, work):
    for directory in ("first", "second"):
        (work / directory).mkdir()
    checked = 0
    for bits in (32, 64):
        fixtures(work, bits)
        for llvm in (False, True):
            program = "ld.lld" if llvm else ("i686" if bits == 32 else "x86_64") + "-w64-mingw32-ld.bfd"
            ref = reference_lld("ld.lld") if llvm else bfd
            named = work / (program + (".exe" if os.name == "nt" else ""))
            if not named.exists():
                if os.name == "nt":
                    shutil.copy2(linker, named)
                else:
                    named.symlink_to(linker)
            drivers = ([named], [linker, "-flavor", "ld.lld"] if llvm else [linker])
            base = ["-m", "i386pe" if bits == 32 else "i386pep", "-e", "_picked" if bits == 32 else "picked", "root.o"]
            for index, library in enumerate(NAMES):
                for reverse, joined in product((False, True), repeat=2):
                    dirs = ("second", "first") if reverse else ("first", "second")
                    request = ["-l" + library] if joined else ["-l", library]
                    flags = [*base, *("-L" + d for d in dirs), *request]
                    expected = outcome([ref], work, flags)
                    if expected[0] != (200 if reverse else 100) + index:
                        raise ValueError((ref, flags, expected))
                    for driver in drivers:
                        actual = outcome(driver, work, flags)
                        if actual != expected:
                            raise ValueError((driver, flags, expected, actual))
                        checked += 1
            # The one-dash output operand leaves selection to -lfoo=bar.
            header_cases = ([], ["--large-address-aware"]) if bits == 32 else ([],)
            for switches in header_cases:
                flags = [*base, "-Lfirst", "-o", "-large-address-aware", *switches, "-lfoo=bar"]
                expected = outcome([ref], work, flags)
                if expected[0] != 100 + NAMES.index("foo=bar") or (switches and not expected[1]):
                    raise ValueError((ref, flags, expected))
                for driver in drivers:
                    actual = outcome(driver, work, flags)
                    if actual != expected:
                        raise ValueError((driver, flags, expected, actual))
                    checked += 1
            # A one-dash word in an output operand cannot also select its archive.
            for prefix in ([], ["-o", "-large-address-aware"]):
                flags = [*base, *prefix, "-Lfirst", "-lmissing=tail"]
                for driver in ([ref], *drivers):
                    outcome(driver, work, flags, "-lmissing=tail")
                    checked += 1
    return checked


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    parser.add_argument("--gnu-ld", default=os.environ.get("BALD_REFERENCE_GNU_LD", "ld.bfd"))
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        print(f"Verified {survey(args.linker.resolve(strict=True), args.gnu_ld, Path(directory))} PE library checks.")
