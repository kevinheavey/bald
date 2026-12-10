"""Check the COFF protection switches against the emitted extended DLL characteristics record."""

import argparse
from itertools import product
from pathlib import Path
import re
import struct
import tempfile

from pe_cli_headers import drivers, entry_object, link
from pe_verify import Checker, DEBUG, Image


FLAGS = {"/cetcompat": 1, "/cetcompatstrict": 2, "/cetipvalidationrelaxed": 4,
         "/cetdynamicapisinproc": 8, "/hotpatchcompatible": 128}
PADDING_ERROR = "/hotpatchcompatible: requires at least 6 bytes of /functionpadmin"


def records(path, bits):
    pe = Image(path.read_bytes())
    if pe.ptr * 8 != bits:
        raise ValueError(("wrong PE width", path))
    read = Checker(pe).read
    rva, length = pe.directory(DEBUG)
    if length % 28 or (rva == 0) != (length == 0):
        raise ValueError(("bad debug directory", rva, length))
    values = []
    for offset in range(0, length, 28):
        kind, size, address, raw = struct.unpack_from("<IIII", read(rva + offset, 28), 12)
        if kind == 20:
            data = pe.data[raw:raw + size]
            if size != 4 or data != read(address, 4):
                raise ValueError(("invalid extended characteristics record", size, address, raw))
            values.append(struct.unpack("<I", data)[0])
    return values


def histories(bits):
    # Every reachable starting set, followed by clearing each switch independently.
    for states in product((False, True), repeat=len(FLAGS)):
        selected = [name for name, yes in zip(FLAGS, states) if yes]
        mask = sum(FLAGS[name] for name in selected)
        yield ["/functionpadmin:6", *selected], mask
        for name, bit in FLAGS.items():
            yield ["/functionpadmin:6", *selected, name + ":no"], mask & ~bit

    for padding, enabled in product([(), ("/functionpadmin",), ("/functionpadmin:5",),
                                     ("/functionpadmin:6",), ("/functionpadmin:6", "/functionpadmin:5"),
                                     ("/functionpadmin:5", "/functionpadmin:6")], (False, True)):
        flags = ["/hotpatchcompatible", *padding]
        if not enabled:
            flags.append("/hotpatchcompatible:no")
        adequate = padding and (padding[-1] == "/functionpadmin:6" or
                                padding[-1] == "/functionpadmin" and bits == 64)
        mask = FLAGS["/hotpatchcompatible"] if enabled else 0
        yield flags, None if enabled and not adequate else mask

    # The extended record can share the directory with CodeView or live in .cvinfo.
    for layout in ("/build-id", "/nodbgdirmerge", "/brepro"):
        yield [layout, "/cetcompatstrict"], 2
        yield [layout, "/cetcompatstrict", "/cetcompatstrict:no"], 0


def alias_histories():
    tables = Path(__file__).resolve().parents[1] / "crates/bald-driver-options/tests/data"
    families = {word for line in (tables / "coff-option-effects.txt").read_text().splitlines()
                if (parts := line.split()) and parts[0] in ("cet", "hotpatch") for word in parts[1:]}
    expected = {name + suffix for name in FLAGS for suffix in ("", ":no")}
    if families != expected:
        raise ValueError(("unaccounted COFF protection spellings", families ^ expected))
    seen = set()
    for line in (tables / "coff-alias-groups.txt").read_text().splitlines():
        aliases = line.split()
        matches = families.intersection(aliases)
        if not matches:
            continue
        canonical, = matches
        seen.add(canonical)
        name = canonical.removesuffix(":no")
        clearing = canonical.endswith(":no")
        previous = name if clearing else name + ":no"
        for alias in aliases:
            yield ["/functionpadmin:6", previous, alias.upper()], 0 if clearing else FLAGS[name]
    if seen != expected:
        raise ValueError(("missing alias groups", expected - seen))


def extended_characteristics_survey(bald, work):
    _, reference, (named, auto) = next(drivers(bald, None, work))
    checked = 0
    for bits in (32, 64):
        obj = entry_object(work, bits)
        selected = [bald, "-flavor", "lld-link", "--no-fork"]
        contexts = [
            (histories(bits), [reference, named, auto]),
            (alias_histories(), [reference, named, selected]),
        ]
        for cases, commands in contexts:
            for flags, expected in cases:
                for command in commands:
                    run, path = link(command, ["/subsystem:console", *flags], obj, work, bits, True)
                    if expected is None:
                        lines = [re.sub(r"^.*?: error(?:\[[^]]+\])?: ", "", line) for line in run.stderr.splitlines()]
                        valid = run.returncode == 1 and not path.exists() and lines == [PADDING_ERROR]
                    else:
                        valid = (run.returncode == 0 and not run.stderr and path.exists() and
                                 records(path, bits) == ([expected] if expected else []))
                    if not valid:
                        raise ValueError((command, bits, flags, expected, run.stderr, path.exists()))
                    checked += 1
    return checked


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", required=True, type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temporary:
        count = extended_characteristics_survey(args.linker.resolve(strict=True), Path(temporary))
    print(f"Checked the PE debug record or hot-patch diagnostic on {count} links.")
