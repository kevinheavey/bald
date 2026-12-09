"""Compare GNU PE emulation-specific image-base options, diagnostics and PE headers."""

import argparse
from itertools import product
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile


ENABLE = "--enable-auto-image-base"
START = ENABLE + "=0x30000000"
DISABLE = "--disable-auto-image-base"
BASE = "--image-base=0x41000000"
RESTRICTED = (START, "-enable-auto-image-base=", "--large-address-aware", "--disable-high-entropy-va")


def outcome(work, driver, args, env):
    image = work / "out.dll"
    image.unlink(missing_ok=True)
    run = subprocess.run([driver, *args, "-o", image.name], cwd=work, env=env,
                         text=True, capture_output=True, timeout=20)
    if run.returncode:
        if run.returncode < 0 or image.exists() or not run.stderr:
            raise ValueError((driver, args, run))
        first = run.stderr.splitlines()[0]
        for flag in RESTRICTED:
            if first.endswith((f"unrecognized option '{flag}'", f"unrecognized option: {flag}")):
                return "unrecognized", flag
        raise ValueError((driver, args, run.stderr))
    if run.stderr:
        raise ValueError((driver, args, run.stderr))
    if not image.exists():
        if "--help" in args and "option" in run.stdout.lower():
            return "help"
        if "--version" in args and "GNU ld" in run.stdout:
            return "version"
        raise ValueError((driver, args, run.stdout))
    data = image.read_bytes()
    header = struct.unpack_from("<I", data, 0x3c)[0]
    if data[header:header + 4] != b"PE\0\0":
        raise ValueError("missing PE header")
    magic = struct.unpack_from("<H", data, header + 24)[0]
    fmt, offset = {0x10b: ("<I", 28), 0x20b: ("<Q", 24)}[magic]
    return magic, struct.unpack_from(fmt, data, header + 24 + offset)[0]


def survey(linker, reference, work):
    checked = 0
    for bits in (32, 64):
        i386 = bits == 32
        target = "i686" if i386 else "x86_64"
        named = work / (target + "-w64-mingw32-ld.bfd" + (".exe" if os.name == "nt" else ""))
        if os.name == "nt":
            shutil.copy2(linker, named)
        else:
            named.symlink_to(linker)
        machine = "i386pe" if i386 else "i386pep"
        other = "i386pep" if i386 else "i386pe"
        obj = work / (target + ".obj")
        subprocess.run(["clang", "--target=" + target + "-windows-msvc", "-c", "-x", "c", "-", "-o", obj],
                       input=b"int entry(void) { return 1; }", check=True)
        common = ("-e", "_entry" if i386 else "entry", obj.name)
        env = {**os.environ, "LC_ALL": "C"}
        env.pop("LDEMULATION", None)

        def compare(args, *, implicit=False, ldemulation=None):
            nonlocal checked
            # The target-prefixed GNU driver supplies the same default as -m.
            ref_args = ("-m", machine, *args) if implicit else args
            environment = {**env, "LDEMULATION": ldemulation} if ldemulation else env
            expected = outcome(work, reference, ref_args, environment)
            for driver in ((named,) if implicit or ldemulation else (named, linker)):
                actual = outcome(work, driver, args, environment)
                if actual != expected:
                    raise ValueError((driver, args, expected, actual))
                checked += 1

        for dll, pair in product((False, True), product((ENABLE, START, DISABLE, BASE), repeat=2)):
            flags = ("--shared", *pair) if dll else pair
            compare(("-m", machine, *flags, *common))
        for flag in RESTRICTED:
            compare((flag, *common), implicit=True)
            for selector in (("-m", machine), ("-m" + machine,)):
                compare(("-m", other, flag, *selector, *common))
                compare((*selector, flag, *common))
            for phase in ("--help", "--version"):
                compare(("-m", machine, phase, flag))
                compare((flag, "-m", machine, phase))
        for selected in (machine, "gld" + machine):
            compare((START, *common), ldemulation=selected)
            compare((START, "--version"), ldemulation=selected)
        compare((START, "-m", machine, *common), ldemulation=other)
        for first, second in product(RESTRICTED, repeat=2):
            compare(("-m", machine, first, second, *common))
        forbidden = "--disable-high-entropy-va" if i386 else START
        compare(("-m", machine, "absent.obj", forbidden))
        compare(("-m", machine, forbidden, "absent.obj"))
    return checked


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", required=True, type=Path)
    parser.add_argument("--gnu-ld", default=os.environ.get("BALD_REFERENCE_GNU_LD", "ld.bfd"))
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        print(f"Checked {survey(args.linker.resolve(strict=True), args.gnu_ld, Path(directory))} GNU PE comparisons.")
