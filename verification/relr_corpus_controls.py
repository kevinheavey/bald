"""Vary the input objects under a fixed linked ELF and source manifest."""

from pathlib import Path
import shutil
import subprocess

from relr_images import Elf, require

DIFFERENT = "different input object fields"


def cases(image, w):
    raw = image.data

    def change(at, value, size):
        encoded = value.to_bytes(size, "little")
        return raw[:at] + encoded + raw[at + size:]

    def flip(at):
        return change(at, raw[at] ^ 1, 1)

    data, = [s for s in image.sections if s["name"] == ".data"]
    rel, = [s for s in image.sections if s["name"] in (".rel.data", ".rela.data")]
    symtab = image.sections[rel["link"]]
    symbols = image.symbols(symtab)
    indices = {s["name"]: i for i, s in enumerate(symbols)}
    pivot = symtab["offset"] + indices["pivot"] * symtab["entsize"]
    slot = symtab["offset"] + indices["north"] * symtab["entsize"]
    record = rel["offset"]
    first, _, _, _ = image.relocations(rel)[0]
    literal = data["offset"] + first
    header = image.shoff + image.shentsize * rel["idx"]
    table = image.shoff + image.shentsize * symtab["idx"]
    addend = literal if w == 4 else record + 2 * w
    info = record + w
    index = info + (1 if w == 4 else 4)
    yield "original", raw, None
    yield "truncated", raw[:image.shoff], "section headers"
    yield "wrong-machine", flip(18), "expected x86 ELF"
    yield "wrong-class", change(4, 2 if w == 4 else 1, 1), "expected x86 ELF"
    yield "not-relocatable", change(16, 3, 2), "expected x86 ELF"
    yield "bad-extent", change(header + 8 + 2*w, len(raw), w), "invalid input section extent"
    yield "partial-record", change(header + 8 + 3*w, rel["size"] - 1, w), "bad static relocation table"
    yield "bad-symtab-link", change(header + 8 + 4*w, 0, 4), "bad static relocation table"
    yield "bad-strtab-link", change(table + 8 + 4*w, 0, 4), "bad symbol or string table"
    yield "wrong-symbol-stride", flip(table + 16 + 5*w), "bad symbol or string table"
    yield "outside-data", change(slot + w, data["size"], w), "invalid object data extent"
    yield "before-first-slot", flip(literal - 1), None
    yield "changed-static-addend", flip(addend), DIFFERENT
    yield "wrong-record-kind", flip(info), "expected absolute data relocation"
    yield "unknown-symbol", change(index, 255, 1), "relocation symbol index"
    yield "other-definition", change(index, indices["tail"], 1), DIFFERENT
    yield "duplicate-slot", change(record + rel["entsize"], first, w), "unmatched static relocation"
    yield "misaligned-record", flip(record), "unmatched static relocation"
    yield "wrong-symbol-size", flip(slot + 2 * w), "invalid object data extent"
    yield "moved-symbol", flip(pivot + w), "changed definition spacing"
    yield "strong-pivot", change(pivot + (12 if w == 4 else 4), 16, 1), "wrong input definition"
    # A static x86-64 absolute relocation takes its addend from the RELA
    # record. A changed original destination must remain unobservable.
    if w == 8:
        yield "explicit-input", flip(literal), None


def verify(command, stream, width):
    # Step one of the packed history has a relocation at every slot.
    rows = [line.split("|") for line in stream.read_text().splitlines()]
    image, mode, present, anchor, fields, directory = next(
        row for row in rows if Path(row[0]).name == "1-clean.elf" and row[2] == "1")
    changed = stream.parent / "controls"
    shutil.copytree(directory, changed)
    object_path = changed / "north.o"
    original = object_path.read_bytes()
    accepted = rejected = 0

    def check(label, words, reason):
        nonlocal accepted, rejected
        line = f"{image}|{mode}|{present}|{anchor}|{words}|{changed}\n"
        run = subprocess.run(command, input=line, capture_output=True, text=True, timeout=60)
        if reason is None:
            ok = run.returncode == 0 and "Checked 1 ELF images" in run.stdout
            accepted += 1
        else:
            ok = run.returncode != 0 and f"{image}: {reason}" in run.stderr
            rejected += 1
        require(ok, f"{label} expected {reason or 'acceptance'}, got {run.returncode}: "
                    f"{run.stdout}{run.stderr}")

    for label, sample, reason in cases(Elf(original), width):
        require(label == "original" or sample != original, f"{label}: unchanged input")
        object_path.write_bytes(sample)
        check(label, fields, reason)
    object_path.write_bytes(original)
    # The same multiset of physical fields still passes an address-sorted
    # check. The object association must reject the wrong source order.
    words = fields.split(",")
    words[:6] = words[3:6] + words[:3]
    check("swapped-source-fields", ",".join(words), DIFFERENT)
    # A formerly undefined reference becomes a second definition.
    other_path = changed / "east.o"
    other = Elf(other_path.read_bytes())
    table, = [s for s in other.sections if s["type"] == 2]
    index, = [i for i, s in enumerate(other.symbols(table)) if s["name"] == "target"]
    offset = table["offset"] + index * table["entsize"] + (14 if width == 4 else 6)
    data = bytearray(other.data)
    data[offset] = 1
    other_path.write_bytes(data)
    check("two-definitions", fields, "conflicting or missing definitions")

    # Step zero has no input data relocations apart from the odd control.
    image, mode, present, anchor, fields, directory = next(
        row for row in rows if Path(row[0]).name == "0-clean.elf")
    shutil.copytree(directory, changed, dirs_exist_ok=True)
    empty = Elf(object_path.read_bytes())
    section, = [s for s in empty.sections if s["name"] == ".data"]
    data = bytearray(empty.data)
    data[section["offset"]] ^= 1
    object_path.write_bytes(data)
    check("changed-constant", fields, DIFFERENT)
    print(f"ELF{8 * width} object checks accepted {accepted} controls and rejected {rejected} changes", flush=True)
