"""Negative controls for the Lean static unwind certificate."""

from pathlib import Path
import struct

from elf_facts import Elf
from static_elf_verification import require, section


def controls(trace, changed):
    def flip(row, path, offset, reason):
        data = bytearray(path.read_bytes())
        data[offset] ^= 1
        changed(row, path, data, reason)

    seed = trace.links[0].split()
    obj = Path(seed[3]) / "left.o"
    src = Elf(obj.read_bytes())
    source = section(src, ".eh_frame")["offset"]
    reloc = section(src, ".rela.eh_frame")["offset"]
    flip(seed, obj, source + 17, "unsupported input CFI")
    flip(seed, obj, source + 36, "invalid input FDE range")
    flip(seed, obj, reloc + 16, "invalid unwind relocation")

    path = Path(seed[1])
    elf = Elf(path.read_bytes())
    frame = section(elf, ".eh_frame")
    hdr = section(elf, ".eh_frame_hdr")["offset"]
    ph = next(i for i, p in enumerate(elf.segments) if p["type"] == 0x6474e550)
    flip(seed, path, elf.phoff + ph * elf.phentsize + 32, "invalid PT_GNU_EH_FRAME")
    flip(seed, path, hdr + 4, "invalid unwind header")
    flip(seed, path, hdr + 12, "invalid unwind search key")
    flip(seed, path, hdr + 16, "invalid FDE pointer")
    flip(seed, path, frame["offset"] + 28, "invalid output FDE")
    flip(seed, path, frame["offset"] + frame["size"] - 4, "invalid unwind extent")

    # Correct entries in the wrong order break predecessor search.
    data = bytearray(elf.data)
    data[hdr+12:hdr+28] = data[hdr+20:hdr+28] + data[hdr+12:hdr+20]
    changed(seed, path, data, "unwind coverage mismatch")

    gc = next(line.split() for line in trace.links if "--gc-sections" in line.split())
    fresh = Path(gc[2])
    flip(gc, fresh, section(Elf(fresh.read_bytes()), ".eh_frame")["offset"] + 36,
         "unwind coverage mismatch")

    for line in trace.layout[::2]:
        sites, meta = line.split(" | ")
        body, jump = map(int, meta.split()[:2])
        if not jump:
            continue
        image = Path(sites.split()[0])
        row = next(link.split() for link in trace.links if link.split()[1] == str(image))
        elf = Elf(image.read_bytes())
        frame = section(elf, ".eh_frame")
        hdr = section(elf, ".eh_frame_hdr")
        base = frame["offset"]
        # Revive a retired range without indexing it.
        retired = next(p for p in range(base, base + frame["size"] - 4, 24)
                       if elf.u("I", p + 4)[0] and not elf.u("I", p + 12)[0])
        flip(row, image, retired + 12, "unwind coverage mismatch")

        # Corrupt both the index and FDE consistently to cover the public
        # jump instead of the current body. Only the ET_REL ranges detect it.
        entry, = (p["vaddr"] + jump - p["offset"] for p in elf.segments
                  if p["type"] == 1 and p["offset"] <= jump < p["offset"] + p["filesz"])
        require(entry != body, "expected forwarding entry")
        key = next(p for p in range(hdr["offset"] + 12, hdr["offset"] + hdr["size"], 8)
                   if hdr["addr"] + elf.u("i", p)[0] == body)
        fde = hdr["addr"] + elf.u("i", key + 4)[0]
        data = bytearray(elf.data)
        struct.pack_into("<i", data, key, entry - hdr["addr"])
        struct.pack_into("<i", data, base + fde - frame["addr"] + 8, entry - (fde + 8))
        table = hdr["offset"] + 12
        rows = sorted(struct.iter_unpack("<ii", data[table:hdr["offset"] + hdr["size"]]))
        for i, pair in enumerate(rows):
            struct.pack_into("<ii", data, table + 8 * i, *pair)
        changed(row, image, data, "unwind coverage mismatch")
        print("Lean rejected corrupt CFI, FDEs, search tables and stale unwind ranges.", flush=True)
        return
    raise ValueError("no forwarded image for unwind controls")
