"""Read subsystem, OS and image versions from PE32 and PE32+ links."""

import argparse
from pathlib import Path
import shutil
import struct
import tempfile

from pe_cli_headers import drivers, entry_object, inventory_operands, link, optional_header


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
        # The winning name and the winning components can come from
        # different options. Only their final values have to be valid.
        yield "--subsystem=bad:7.2", "--subsystem=console", "--major-os-version=8"
        yield "-subsystem", "windows:bad.2", "--major-subsystem-version", "7"
        yield "--subsystem=windows:7.bad", "--minor-subsystem-version=3"
        yield "--major-subsystem-version=bad", "--subsystem=windows:7.2"
        yield "--minor-subsystem-version=bad", "--subsystem=windows:7.0"
        yield "--subsystem=windows:bad", "--subsystem=console"
        yield "--subsystem=default:7.2",
        yield "--subsystem=console,7.0",
        yield "--Xlink=/version:bad", "--Xlink", "-version:2.3"
        for bad, good in (("--subsystem=bad", "/subsystem:windows,5.3"),
                          ("--major-os-version=bad", "-?OSVERSION:6.2"),
                          ("--minor-subsystem-version=bad", "/?SUBSYSTEM:windows,7.1")):
            yield "--Xlink=" + good, bad
            yield bad, "--Xlink", good
        for forwarded in ("/subsystem:windows,5.3", "/osversion:4.5", "/version:1.2"):
            for flags in [("--major-os-version=12", "--subsystem=console:8.3"),
                          ("--minor-subsystem-version=4", "--subsystem=console:8")]:
                yield "--Xlink=" + forwarded, *flags
                yield *flags, "--Xlink", forwarded


def inventory_cases(grammar):
    if grammar == "coff":
        base = "/subsystem:console"
        values = {"os-version": "12.3", "image-version": "12.3", "subsystem": "windows,7.9"}
    else:
        base = "--subsystem=console"
        values = {"os-version": "12", "image-version": "12", "subsystem": "windows:7.9", "subsystem-version": "12"}
    for words in inventory_operands(grammar, values):
        yield base, *words


def header(command, flags, obj, work, bits, coff):
    result, image = link(command, flags, obj, work, bits, coff)
    if result.returncode:
        raise ValueError((command, flags, result.returncode, result.stderr))
    data = optional_header(image, bits)
    return (*struct.unpack_from("<6H", data, 40), *struct.unpack_from("<H", data, 68))


def survey(bald, gnu, work):
    count = 0
    inventory_count = 0
    failures = []
    for bits in (32, 64):
        obj = entry_object(work, bits)
        for grammar, reference, candidates in drivers(bald, gnu, work):
            coff = grammar == "coff"
            for cases, inventory in ((histories(coff, grammar == "mingw"), False), (inventory_cases(grammar), True)):
                for flags in cases:
                    expected = header(reference, flags, obj, work, bits, coff)
                    for command in candidates:
                        got = header(command, flags, obj, work, bits, coff)
                        count += 1
                        inventory_count += int(inventory)
                        if got != expected:
                            failures.append((bits, grammar, command, flags, got, expected))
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
