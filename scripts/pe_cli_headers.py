"""Reference and Bald link fixtures for checking PE optional-header fields."""

import os
from pathlib import Path
import shutil
import struct
import subprocess

from reference_lld import EXE, reference_lld


def entry_object(work, bits, *, function_sections=False):
    obj = work / f"entry{bits}.obj"
    target = "i686-windows-msvc" if bits == 32 else "x86_64-windows-msvc"
    flags = ["-ffunction-sections"] if function_sections else []
    subprocess.run(["clang", "--target=" + target, *flags, "-x", "c", "-c", "-", "-o", obj], check=True,
                   input="int entry(void) { return 0; }", text=True)
    return obj


def drivers(bald, gnu, work):
    for grammar, name, reference in (("coff", "lld-link", reference_lld("lld-link")),
                                     ("mingw", "ld.lld", reference_lld("ld.lld")),
                                     ("gnu-pe", "x86_64-w64-mingw32-ld.bfd", gnu)):
        alias = work / (name + EXE)
        if not alias.exists():
            if os.name == "nt":
                shutil.copy2(bald, alias)
            else:
                alias.symlink_to(bald)
        alternate = [bald, "-flavor", "ld.lld"] if grammar == "mingw" else [bald]
        yield grammar, [reference], ([alias, "--no-fork"], [*alternate, "--no-fork"])


def link(command, flags, obj, work, bits, coff):
    image = work / "output.exe"
    image.unlink(missing_ok=True)
    base = (["/entry:entry", "/nodefaultlib", "/safeseh:no", "/out:output.exe"] if coff else
            ["-m", "i386pe" if bits == 32 else "i386pep", "-e", "_entry" if bits == 32 else "entry", "-o", "output.exe"])
    result = subprocess.run([*command, *base, *flags, obj], cwd=work, capture_output=True, text=True, timeout=15)
    return result, image


def optional_header(image, bits):
    data = image.read_bytes()
    pe, = struct.unpack_from("<I", data, 0x3c)
    optional = pe + 24
    magic, = struct.unpack_from("<H", data, optional)
    if data[pe:pe + 4] != b"PE\0\0" or magic != (0x10b if bits == 32 else 0x20b):
        raise ValueError((image, "wrong PE header or width", bits))
    return memoryview(data)[optional:]


def inventory_operands(grammar, values):
    tables = Path(__file__).resolve().parents[1] / "crates/bald-driver-options/tests/data"
    rows = (tables / f"{grammar}-option-effects.txt").read_text().splitlines()
    seen = set()
    for line in rows:
        fields = line.split()
        if not fields or fields[0] not in values:
            continue
        family = fields[0]
        seen.add(family)
        value = values[family]
        if grammar == "coff":
            for spelling in fields[1:]:
                for prefix in ("/", "-", "/?", "-?"):
                    yield (prefix + spelling.removeprefix("/").upper() + value,)
        elif grammar == "gnu-pe":
            for spelling in fields[1:]:
                if not spelling.endswith("="):
                    raise ValueError(("expected a required GNU PE operand", spelling))
                # BFD reads -major-* and -minor-* as joined -m emulations.
                for prefix in (("--",) if spelling.startswith("m") else ("-", "--")):
                    yield (prefix + spelling + value,)
                    yield prefix + spelling[:-1], value
        else:
            role = fields[1]
            for spelling in fields[2:]:
                if role == "joined" and spelling.endswith("="):
                    yield (spelling + value,)
                elif role == "separate":
                    yield spelling, value
                else:
                    raise ValueError(("unexpected MinGW operand role", role, spelling))
    if seen != set(values):
        raise ValueError(("missing PE option families", grammar, sorted(values.keys() - seen)))
