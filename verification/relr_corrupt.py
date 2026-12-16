#!/usr/bin/env python3
"""Replay controlled changes to generated ELF images through the Lean checker.

Supply the Bald ELF64 and ELF32 manifests from relr_images.py and set
LEAN_PATH to the compiled proof modules. The altered files are inert data.
This test never runs the binaries.
"""

import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from lean_replay import lean_command
from elf_facts import Elf


def cases(image, fields, w):
    raw = image.data
    maximum = (1 << (8 * w)) - 1

    def put(at, value, length=w):
        data = bytearray(raw)
        data[at:at + length] = value.to_bytes(length, "little")
        return data

    def flip(at, mask=1):
        return put(at, raw[at] ^ mask, 1)

    def section(name):
        row, = [s for s in image.sections if s["name"] == name]
        return row

    def data_offset(kind):
        address = next(site for site, k, _ in fields if k == kind)
        data = section(".data")
        off = address - data["addr"]
        if not 0 <= off <= data["size"] - w:
            raise RuntimeError("field outside input .data")
        return data["offset"] + off

    # Use section metadata to choose offsets, independent of Lean's
    # program-header parser. The checker must also work without sections.
    relr = section(".relr.dyn")["offset"]
    other = section(".rel.dyn" if w == 4 else ".rela.dyn")["offset"]
    dynamic = section(".dynamic")
    tags = {}
    for at in range(dynamic["offset"], dynamic["offset"] + dynamic["size"], 2 * w):
        key = int.from_bytes(raw[at:at + w], "little")
        if key == 0:
            break
        tags[key] = at
    loads = []
    for i, segment in enumerate(image.segments):
        header = image.phoff + i * image.phentsize
        if segment["type"] == 1:
            loads.append((header, segment))
        if segment["type"] == 2:
            dyn = header

    yield "clean", raw, None
    stripped = put(24 + 2 * w, 0)
    end = 52 if w == 4 else 64
    stripped[end - 6:end] = bytes(6)
    yield "no-section-directory", stripped, None
    if w == 8:
        # r_addend is authoritative for RELA. The loader replaces the
        # field regardless of its unrelocated contents.
        yield "ignored-rela-destination", flip(data_offset(1)), None

    last = max(seg["offset"] + seg["filesz"] for _, seg in loads)
    yield "truncated-load", raw[:last - 1], "invalid or overlapping load segments"
    yield "overlapping-loads", put(loads[1][0] + 2 * w, loads[0][1]["vaddr"]), "invalid or overlapping load segments"
    yield "missing-dynamic", put(dyn, 0, 4), "expected one PT_DYNAMIC"
    yield "wrong-dynamic-offset", flip(dyn + w), "PT_DYNAMIC mapping"
    yield "short-dynamic", put(dyn + 4 * w, 2 * w - 1), "truncated PT_DYNAMIC"

    yield "dangling-relr-tags", put(tags[37], 0x6FFF0001), "incomplete dynamic table tags"
    yield "duplicate-relr", put(tags[37], 36), "duplicate dynamic tag"
    yield "wrong-stride", put(tags[37] + w, 2 * w), "bad dynamic entry size or length"
    yield "partial-last-entry", flip(tags[35] + w), "bad dynamic entry size or length"
    yield "unmapped-relr", put(tags[36] + w, maximum), "unmapped dynamic table"
    count = tags[0x6FFFFFFA if w == 4 else 0x6FFFFFF9]
    yield "excess-relcount", put(count + w, maximum), "relative count exceeds table"
    yield "unknown-tag", put(count, 0x60000123), "outside relative-only ELF subset"
    yield "unexpected-jmprel", put(count, 23), "outside relative-only ELF subset"

    yield "wrong-literal", flip(relr, 2), "certificate rejected [packed sites"
    yield "lost-bitmap-slot", flip(relr + 2 * w - 1, 128), "certificate rejected [packed sites"
    yield "wrong-implicit-value", flip(data_offset(2)), "certificate rejected [addends]"
    yield "wrong-constant", flip(data_offset(0)), "certificate rejected [addends]"
    yield "residual-with-symbol", flip(other + w + (1 if w == 4 else 4)), "unsupported residual relocation"
    yield "wrong-residual-address", flip(other), "certificate rejected [actions]"
    if w == 8:
        yield "wrong-rela-value", flip(other + 2 * w), "certificate rejected [actions]"
    else:
        yield "wrong-rel-value", flip(data_offset(1)), "certificate rejected [addends]"


def verify(manifest, width, directory):
    # The first packed fresh link has both dense and constant lanes.
    rows = (line.split("|") for line in manifest.read_text().splitlines())
    path, mode, tag, target, data = next(row for row in rows if row[1:3] == ["fresh", "1"])
    image = Elf(Path(path).read_bytes())
    if image.is64 != (width == 8):
        raise RuntimeError(f"wrong ELF class in {manifest}")
    numbers = iter(map(int, data.split(",")))
    fields = list(zip(numbers, numbers, numbers, strict=True))
    accepted = rejected = 0
    for label, raw, reason in cases(image, fields, width):
        sample = directory / (label + ".elf")
        if label != "clean" and raw == image.data:
            raise RuntimeError(f"{label}: unchanged input")
        sample.write_bytes(raw)
        record = f"{sample}|{mode}|{tag}|{target}|{data}\n"
        check = subprocess.run(lean_command("RelrImages"),
                               cwd=ROOT, input=record, capture_output=True, text=True, timeout=90)
        if reason is None:
            ok = check.returncode == 0 and "Checked 1 ELF images" in check.stdout
            accepted += 1
        else:
            ok = check.returncode != 0 and f"{sample}: {reason}" in check.stderr
            rejected += 1
        if not ok:
            raise RuntimeError(f"ELF{8 * width} {label}: expected {reason or 'acceptance'}, "
                               f"got {check.returncode}\n{check.stdout}{check.stderr}")
    print(f"ELF{8 * width} accepted {accepted} controls and rejected {rejected} altered images")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest64", type=Path)
    parser.add_argument("manifest32", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="relr-controls-") as directory:
        verify(args.manifest64, 8, Path(directory))
        verify(args.manifest32, 4, Path(directory))


if __name__ == "__main__":
    main()
