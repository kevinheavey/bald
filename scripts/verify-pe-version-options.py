"""Read subsystem, OS and image versions from PE32 and PE32+ links."""

import argparse
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

from reference_lld import EXE, reference_lld


def histories(coff, mingw):
    if coff:
        names = ("/subsystem:windows,7.9", "/subsystem:console,8", "/subsystem:console", "/subsystem:console,8.3")
        controls = ("/osversion:12.4", "/version:5.2")
        yield ("/subsystem:console",)
    else:
        names = ("--subsystem=windows:7.9", "--subsystem=console:8", "--subsystem=console", "--subsystem=console:8.3")
        controls = tuple(f"--{part}-{field}-version={value}"
                         for part, value in (("major", 12), ("minor", 4)) for field in ("os", "image", "subsystem"))
        yield ("--subsystem=console",)
    for name in names:
        yield names[0], name
        for control in controls:
            yield control, names[0], name
            yield names[0], control, name
            yield names[0], name, control
    if not coff:
        # Separate operands and independently replaced major and minor fields.
        yield "--minor-subsystem-version", "4", "--subsystem", "console:8", "--major-os-version", "12"
        yield "--subsystem", "windows:7.9", "--minor-image-version", "3", "--subsystem", "console"
        yield "--major-os-version=8", "--major-os-version=12", "--subsystem=console:8.3", "--minor-os-version=4"
    else:
        yield "/OSVERSION:8.1", "/VERSION:3", "/SUBSYSTEM:WINDOWS,7.9", "/OSVERSION:12.4", "/VERSION:4.5"
    if mingw:
        for forwarded in ("/subsystem:windows,5.3", "/osversion:4.5", "/version:1.2"):
            for flags in [("--major-os-version=12", "--subsystem=console:8.3"),
                          ("--minor-subsystem-version=4", "--subsystem=console:8")]:
                yield "--Xlink=" + forwarded, *flags
                yield *flags, "--Xlink", forwarded


def inventory_cases(grammar):
    tables = Path(__file__).resolve().parents[1] / "crates/bald-driver-options/tests/data"
    families = {"os-version", "image-version", "subsystem"}
    if grammar != "coff":
        families.add("subsystem-version")
    rows = (tables / f"{grammar}-option-effects.txt").read_text().splitlines()
    seen = set()
    for line in rows:
        fields = line.split()
        if not fields or fields[0] not in families:
            continue
        family = fields[0]
        seen.add(family)
        if grammar == "coff":
            value = "windows,7.9" if family == "subsystem" else "12.3"
            for spelling in fields[1:]:
                for prefix in ("/", "-", "/?", "-?"):
                    yield "/subsystem:console", prefix + spelling.removeprefix("/").upper() + value
        elif grammar == "gnu-pe":
            value = "windows:7.9" if family == "subsystem" else "12"
            for spelling in fields[1:]:
                if not spelling.endswith("="):
                    raise ValueError(("expected a required GNU PE operand", spelling))
                # BFD reads -major-* and -minor-* as joined -m emulations.
                for prefix in (("--",) if spelling.startswith("m") else ("-", "--")):
                    yield "--subsystem=console", prefix + spelling + value
                    yield "--subsystem=console", prefix + spelling[:-1], value
        else:
            value = "windows:7.9" if family == "subsystem" else "12"
            role = fields[1]
            for spelling in fields[2:]:
                if role == "joined" and spelling.endswith("="):
                    yield "--subsystem=console", spelling + value
                elif role == "separate":
                    yield "--subsystem=console", spelling, value
                else:
                    raise ValueError(("unexpected MinGW version operand role", role, spelling))
    if seen != families:
        raise ValueError(("missing PE version families", grammar, sorted(families - seen)))


def header(command, flags, obj, work, bits, coff):
    image = work / "output.exe"
    image.unlink(missing_ok=True)
    base = (["/entry:entry", "/nodefaultlib", "/safeseh:no", "/out:output.exe"] if coff else
            ["-m", "i386pe" if bits == 32 else "i386pep", "-e", "_entry" if bits == 32 else "entry", "-o", "output.exe"])
    result = subprocess.run([*command, *base, *flags, obj], cwd=work, capture_output=True, text=True, timeout=15)
    if result.returncode:
        raise ValueError((command, flags, result.returncode, result.stderr))
    data = image.read_bytes()
    pe, = struct.unpack_from("<I", data, 0x3c)
    optional = pe + 24
    magic, = struct.unpack_from("<H", data, optional)
    if data[pe:pe + 4] != b"PE\0\0" or magic != (0x10b if bits == 32 else 0x20b):
        raise ValueError((command, flags, "wrong PE header or width"))
    return (*struct.unpack_from("<6H", data, optional + 40), *struct.unpack_from("<H", data, optional + 68))


def survey(bald, gnu, work):
    count = 0
    inventory_count = 0
    failures = []
    for bits, target in [(32, "i686-windows-msvc"), (64, "x86_64-windows-msvc")]:
        obj = work / f"entry{bits}.obj"
        subprocess.run(["clang", "--target=" + target, "-x", "c", "-c", "-", "-o", obj], check=True,
                       input="int entry(void) { return 0; }", text=True)
        drivers = (("coff", "lld-link", reference_lld("lld-link")), ("mingw", "ld.lld", reference_lld("ld.lld")),
                   ("gnu-pe", "x86_64-w64-mingw32-ld.bfd", gnu))
        for grammar, name, reference in drivers:
            coff = grammar == "coff"
            alias = work / (name + EXE)
            if not alias.exists():
                if os.name == "nt":
                    shutil.copy2(bald, alias)
                else:
                    alias.symlink_to(bald)
            alternate = [bald, "-flavor", "ld.lld"] if name == "ld.lld" else [bald]
            for cases, inventory in ((histories(coff, grammar == "mingw"), False), (inventory_cases(grammar), True)):
                for flags in cases:
                    expected = header([reference], flags, obj, work, bits, coff)
                    for command in ([alias, "--no-fork"], [*alternate, "--no-fork"]):
                        got = header(command, flags, obj, work, bits, coff)
                        count += 1
                        inventory_count += int(inventory)
                        if got != expected:
                            failures.append((bits, name, command, flags, got, expected))
    if failures:
        first = failures[0]
        raise ValueError(f"{len(failures)} of {count} differed (OS, image, subsystem versions and subsystem ID). "
                         f"first mismatch: {first}")
    return count, inventory_count


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bald", required=True, type=Path)
    parser.add_argument("--gnu-ld", default="ld.bfd")
    args = parser.parse_args()
    gnu = shutil.which(args.gnu_ld)
    if not gnu:
        parser.error(f"missing GNU PE linker {args.gnu_ld}")
    with tempfile.TemporaryDirectory() as directory:
        total, inventory = survey(args.bald.resolve(strict=True), gnu, Path(directory))
        print(f"Verified {total} PE version comparisons, including {inventory} from the spelling inventories.")
