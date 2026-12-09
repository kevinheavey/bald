"""Check which custom sections and debug relocations survive Wasm strip and keep options."""

import argparse
from itertools import product
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from reference_lld import reference_lld
from wasm_gc_support import name, section


METADATA = ("name", "target_features", "producers")
MARKERS = {key: ("payload:" + key).encode() for key in (".debug", ".llvmbc.extra", ".llvmbc", ".llvmcmd")}


def size_at(data, offset):
    size = 0
    for shift in range(0, 35, 7):
        byte = data[offset]
        offset += 1
        size |= (byte & 127) << shift
        if byte < 128:
            return size, offset
    raise ValueError("invalid section length")


def records(data, start):
    while start < len(data):
        kind = data[start]
        size, start = size_at(data, start + 1)
        end = start + size
        if end > len(data):
            raise ValueError("truncated section")
        yield kind, data[start:end]
        start = end


def custom_sections(path):
    data = path.read_bytes()
    if data[:8] != b"\0asm\x01\0\0\0":
        raise ValueError(f"invalid Wasm header in {path}")
    sections = {}
    for kind, payload in records(data, 8):
        if kind == 0:
            length, start = size_at(payload, 0)
            end = start + length
            if end > len(payload):
                raise ValueError("truncated custom section name")
            key = payload[start:end].decode()
            if key in sections:
                raise ValueError(f"duplicate {key} section")
            sections[key] = payload[end:]
    return sections


def check_sections(output, options, expected, payloads):
    sections = custom_sections(output)
    if sections.keys() != expected:
        raise ValueError((options, "missing", expected - sections.keys(), "unexpected", sections.keys() - expected))
    for key in payloads.keys() & expected:
        if sections[key] != payloads[key]:
            raise ValueError((options, "changed payload", key))
    if "name" in expected:
        names = list(records(sections["name"], 0))
        # Subsections zero and one are the module name and function name map.
        for kind, payload in [(0, name(output.name)), (1, b"\x01\x00" + name("entry"))]:
            if [data for code, data in names if code == kind] != [payload]:
                raise ValueError((options, "incorrect name subsection", kind))


def check_relinks(drivers, obj, work, debug, retained, payloads):
    # Producers/features require surviving input, while a final link can synthesize
    # its name section from the symbol table in a stripped partial object.
    partial = work / "partial.o"
    output = work / "final.wasm"
    histories = [
        ((), True, set(METADATA)),
        (("-S",), False, set(METADATA)),
        (("-s",), False, set()),
        (("-s", "--keep-section=name"), False, {"name"}),
        (("--keep-section=producers", "-s"), False, {"producers"}),
        (("-s", "--keep-section=target_features"), False, {"target_features"}),
    ]
    count = 0
    for producer, (first, debug_first, first_metadata) in product(drivers, histories):
        partial.unlink(missing_ok=True)
        subprocess.run([*producer, "-r", *first, obj, "-o", partial], check=True, timeout=20)
        for consumer, (last, debug_last, last_metadata) in product(drivers, histories):
            output.unlink(missing_ok=True)
            command = [*consumer, "--no-entry", "--export=entry", *last, partial, "-o", output]
            subprocess.run(command, check=True, timeout=20)
            expected = retained.keys() | ((first_metadata | {"name"}) & last_metadata)
            if debug_first and debug_last:
                expected |= debug
            check_sections(output, (producer, first, command), expected, payloads)
            count += 1
    return count


def survey(linker, work):
    obj = work / "input.o"
    subprocess.run(["clang", "--target=wasm32", "-g", "-O0", "-x", "c", "-c", "-", "-o", obj],
                   input=b"int entry(void) { return 19; }", check=True)
    with obj.open("ab") as stream:
        for key, payload in MARKERS.items():
            stream.write(section(0, name(key) + payload))
    original = custom_sections(obj)
    debug = {key for key in original if key.startswith(".debug_")}
    relocs = {key for key in original if key.startswith("reloc..debug_")}
    if ".debug_info" not in debug or "reloc..debug_info" not in relocs:
        raise ValueError("fixture must contain DWARF and its relocations")
    named = work / ("wasm-ld.exe" if os.name == "nt" else "wasm-ld")
    if os.name == "nt":
        shutil.copy2(linker, named)
    else:
        named.symlink_to(linker)
    drivers = ([reference_lld("wasm-ld")], [named, "--no-incremental"], [linker, "--no-incremental"])
    output = work / "image.wasm"
    checked = 0
    strips = [(), ("-S",), ("-s",), ("--strip-all", "-S"), ("--strip-debug", "-s")]
    retained = {key: MARKERS[key] for key in (".debug", ".llvmbc.extra")}
    payloads = {**retained, **{key: original[key] for key in ("producers", "target_features")}}
    for partial, strip, mask, keep_first in product((False, True), strips, range(8), (False, True)):
        mode = ["-r"] if partial else ["--no-entry", "--export=entry"]
        selected = {key for bit, key in enumerate(METADATA) if mask & (1 << bit)}
        keep = ["--keep-section=" + key for key in sorted(selected)]
        # Naming debug or bitcode explicitly does not exempt it from stripping or exclusion.
        keep.extend(("-keep-section=.debug_info", "--keep-section", ".llvmbc"))
        if mask & 1:
            keep.extend(("-keep-section", "name"))
        strip_all = "-s" in strip or "--strip-all" in strip
        expected = retained.keys() | (selected if strip_all else set(METADATA))
        if partial:
            expected.add("linking")
        if not strip:
            expected |= debug
            if partial:
                expected |= relocs
        options = [*keep, *strip] if keep_first else [*strip, *keep]
        for driver in drivers:
            output.unlink(missing_ok=True)
            command = [*driver, *mode, *options, "-o", output, obj]
            run = subprocess.run(command, capture_output=True, timeout=20)
            if run.returncode or run.stderr:
                raise ValueError((command, run.stderr))
            check_sections(output, command, expected, payloads)
            checked += 1
    return checked, check_relinks((drivers[0], drivers[2]), obj, work, debug, retained, payloads)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", required=True, type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        direct, relinked = survey(args.linker.resolve(strict=True), Path(directory))
        print(f"Checked {direct} direct links and {relinked} relinked Wasm section tables.")
