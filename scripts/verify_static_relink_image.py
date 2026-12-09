"""Check a static ELF image against a fresh same-placement GNU link of its current direct objects."""

import argparse
from collections import Counter
from pathlib import Path
import re
import struct
import subprocess
import tempfile

from elf_facts import Elf, LINKER_SYMBOLS
from elf_verify import Checker
from static_elf_verification import require, section


def symbols(elf):
    result = {}
    for s in elf.symbols(section(elf, ".symtab")):
        if s["name"] and s["shndx"] and s["type"] not in (3, 4):
            require(s["name"] not in result, f"duplicate symbol table entry {s['name']}")
            result[s["name"]] = s
    return result


def mapped(elf, addr, size, flags):
    loads = [p for p in elf.segments if p["type"] == 1 and p["vaddr"] <= addr
             and addr + size <= p["vaddr"] + p["memsz"]]
    require(len(loads) == 1 and loads[0]["flags"] == flags, f"mapping at {addr:#x} size {size}")
    load = loads[0]
    delta = addr - load["vaddr"]
    stored = min(size, max(0, load["filesz"] - delta))
    start = load["offset"] + delta
    return elf.data[start:start + stored] + bytes(size - stored)


def unwind_records(elf, placements, discarded=()):
    records = []
    for section in (s for s in elf.sections if s["name"] == ".eh_frame" and s["size"]):
        raw = elf.body(section)
        if not any(raw):
            continue
        relas = [s for s in elf.sections if s["type"] == 4 and s["info"] == section["idx"]]
        require(len(relas) == 1, "expected one explicit .eh_frame relocation table")
        table = relas[0]
        symbols = elf.symbols(elf.sections[table["link"]])
        starts = {}
        for offset, info, addend in struct.iter_unpack("<QQq", elf.body(table)):
            symbol = symbols[info >> 32]
            require((info & 0xffffffff) == 2 and symbol["bind"] == 0
                    and (symbol["shndx"] in placements or symbol["shndx"] in discarded) and offset not in starts, "unsupported FDE relocation")
            starts[offset] = (None if symbol["shndx"] in discarded else
                              placements[symbol["shndx"]] + symbol["value"] + addend)
        at = 0
        cies = {}
        while at < len(raw):
            if raw[at:at + 4] == bytes(4):
                require(not any(raw[at:]), "unwind data after terminator")
                break
            require(at + 8 <= len(raw), "truncated unwind record")
            length, back = struct.unpack_from("<II", raw, at)
            end = at + 4 + length
            require(length >= 4 and end <= len(raw), "invalid unwind record")
            if back == 0:
                program = raw[at + 8:end]
                require(program.startswith(bytes.fromhex("017a5200017810011b")), "unsupported CIE encoding")
                cies[at] = program
            else:
                require(length >= 13 and at + 8 in starts, "missing FDE PC relocation")
                require(raw[at + 16] == 0, "unsupported FDE augmentation")
                span, = struct.unpack_from("<I", raw, at + 12)
                start = starts.pop(at + 8)
                if start is not None:
                    records.append((start, span, cies[at + 4 - back], raw[at + 16:end]))
            at = end
        require(not starts, "unconsumed FDE relocation")
    return records


def compare(work, objects, image=None, *, gc=False):
    elf = Elf((work / "out").read_bytes() if image is None else image)
    require((elf.is64, elf.e, elf.type, elf.machine) == (True, "<", 2, 62), "expected x86-64 ET_EXEC")
    require(all(p["type"] not in (2, 3) for p in elf.segments), "dynamic executable")
    checks = Checker(elf)
    checks.structure()
    checks.segments()
    checks.symbols()
    require(not checks.problems, checks.problems)
    page_end = 0
    for load in (p for p in elf.segments if p["type"] == 1 and p["memsz"]):
        end = load["vaddr"] + load["memsz"]
        require(load["vaddr"] >= page_end and end <= 1 << 64 and (load["offset"] - load["vaddr"]) % 4096 == 0,
                "invalid or overlapping load pages")
        page_end = (end + 4095) & ~4095
    syms = symbols(elf)
    pieces = []
    frames = []
    files = {}
    for path in objects:
        data = (work / path).read_bytes()
        if gc and data.startswith(b"!<arch>\n"):
            require(re.fullmatch(r"[A-Za-z0-9_]+[.]a", path), "expected a simple archive basename")
            members = subprocess.check_output(["ar", "t", path], cwd=work, text=True).splitlines()
            require(len(members) == len(set(members)), "ambiguous archive member names")
            for member in members:
                require(re.fullmatch(r"[A-Za-z0-9_]+[.]o", member), "expected a simple member basename")
                files[f"{path}:{member}"] = Elf(subprocess.check_output(["ar", "p", path, member], cwd=work))
        else:
            require(re.fullmatch(r"[A-Za-z0-9_]+(?:[.][A-Za-z0-9_]+)*[.]o", path), "expected a simple object basename")
            files[path] = Elf(data)
    defined = {obj: symbols(input_elf) for obj, input_elf in files.items()}
    counts = Counter(name for names in defined.values() for name in names)
    if gc:
        # This first fresh link chooses live sections before we inspect any
        # candidate placement. Each contribution in this fixture has an
        # externally visible, unique symbol to witness that choice.
        subprocess.run(["ld.bfd", "-static", "--gc-sections", "-e", "_start", "-o", "fresh", *objects],
                       cwd=work, check=True)
        fresh = symbols(Elf((work / "fresh").read_bytes()))
    for obj, input_elf in files.items():
        require((input_elf.is64, input_elf.e, input_elf.type, input_elf.machine) == (True, "<", 1, 62),
                "expected x86-64 ET_REL")
        placements = {}
        discarded = set()
        for s in input_elf.sections:
            if not s["flags"] & 2 or not s["size"] or s["name"] == ".eh_frame":
                continue
            require(s["type"] in (1, 8) and (s["flags"] & ~(0x200000 if gc else 0)) in (2, 3, 6)
                    and re.fullmatch(r"[.a-zA-Z0-9_$-]+", s["name"]), f"unsupported section {s['name']}")
            if gc:
                witnesses = [name for name, sym in defined[obj].items()
                             if sym["shndx"] == s["idx"] and sym["bind"] != 0 and counts[name] == 1]
                require(witnesses, f"missing independent GC witness for {obj}({s['name']})")
                if not any(name in fresh for name in witnesses):
                    discarded.add(s["idx"])
                    continue
            anchors = {syms[name]["value"] - sym["value"] for name, sym in defined[obj].items()
                       if sym["shndx"] == s["idx"] and counts[name] == 1 and name in syms}
            require(len(anchors) == 1, f"{obj}({s['name']}) needs an unambiguous placement anchor")
            base, = anchors
            placements[s["idx"]] = base
            pieces.append((base, s["size"], s["name"], obj, 4 | (2 if s["flags"] & 1 else 0)
                           | (1 if s["flags"] & 4 else 0)))
        frames.extend(unwind_records(input_elf, placements, discarded))
    # Give BFD only the placement of each contribution. It resolves every name from
    # the current ET_REL inputs in link order and independently applies every fixup.
    pieces.sort()
    # A literal filename in a BFD script can open the input ahead of its
    # command-line position. The singleton character class matches exactly
    # that filename while leaving its loading order to the command line.
    script = [f".piece{i} {base:#x} : {{ [{obj[0]}]{obj[1:]}({name}) }}"
              for i, (base, _, name, obj, _) in enumerate(pieces)]
    (work / "layout.ld").write_text("ENTRY(_start)\nSECTIONS {\n" + "\n".join(script) +
                                    "\n/DISCARD/ : { *(.eh_frame .note.GNU-stack) }\n}\n")
    subprocess.run(["ld.bfd", "-static", *(["--gc-sections"] if gc else []), "-T", "layout.ld", "-o", "oracle", *objects], cwd=work, check=True)
    reference = Elf((work / "oracle").read_bytes())
    for i, (base, size, name, obj, flags) in enumerate(pieces):
        gold = section(reference, f".piece{i}")
        require((gold["addr"], gold["size"]) == (base, size), f"reference layout for {obj}({name})")
        expected = bytes(size) if gold["type"] == 8 else reference.body(gold)
        require(mapped(elf, base, size, flags) == expected, f"bytes of {obj}({name}) at {base:#x}")
    require(all(not (s["flags"] & 2 and s["size"]) or re.fullmatch(r"[.]piece[0-9]+", s["name"])
                for s in reference.sections), "reference link requires synthetic allocated sections")
    reference_symbols = symbols(reference)
    extra = set(syms) - set(reference_symbols) - LINKER_SYMBOLS - {"__GNU_EH_FRAME_HDR"}
    require(not extra, f"unexpected output symbols {sorted(extra)}")
    for name, expected in reference_symbols.items():
        actual = syms[name]
        fields = ("value", "size", "bind", "type", "vis")
        require(all(actual[k] == expected[k] for k in fields), f"symbol {name}: {actual} vs {expected}")
    require(reference.entry == elf.entry == syms["_start"]["value"], "entry address")
    # Verify the runtime search table, including its order and the FDE that each entry selects.
    if not frames and not any(s["name"] == ".eh_frame_hdr" for s in elf.sections):
        return syms
    hdr = section(elf, ".eh_frame_hdr")
    base = hdr["addr"]
    require(any(p["type"] == 0x6474e550 and p["vaddr"] == base and p["offset"] == hdr["offset"]
                and p["filesz"] == p["memsz"] == hdr["size"] and p["flags"] == 4
                for p in elf.segments), "PT_GNU_EH_FRAME")
    raw = mapped(elf, base, hdr["size"], 4)
    require(raw[:4] == bytes.fromhex("011b033b"), "unexpected EH encodings")
    frame, count = struct.unpack_from("<iI", raw, 4)
    require(base + 4 + frame == section(elf, ".eh_frame")["addr"] and count == len(frames), "EH frame header")
    for i, (start, size, cie_program, fde_program) in enumerate(sorted(frames)):
        key, relative_fde = struct.unpack_from("<ii", raw, 12 + i * 8)
        fde = base + relative_fde
        fde_len, cie, pc, span = struct.unpack("<IIiI", mapped(elf, fde, 16, 4))
        require(fde_len >= 13 and key + base == start and fde + 8 + pc == start and span == size, f"FDE for {start:#x}")
        cie_at = fde + 4 - cie
        cie_len, cie_id = struct.unpack("<II", mapped(elf, cie_at, 8, 4))
        require(cie_len >= 4 and cie_id == 0 and mapped(elf, cie_at + 8, cie_len - 4, 4) == cie_program,
                "CIE instructions")
        require(mapped(elf, fde + 16, fde_len - 12, 4) == fde_program,
                f"FDE instructions at {start:#x}")
    return syms


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("objects", type=Path, nargs="+", help="current relocatable inputs in link order")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        (work / "out").symlink_to(args.output.resolve(strict=True))
        objects = []
        for i, obj in enumerate(args.objects):
            alias = f"unit{i}.o"
            (work / alias).symlink_to(obj.resolve(strict=True))
            objects.append(alias)
        compare(work, objects)
    print("Verified the image against the supplied relocatable inputs.")
