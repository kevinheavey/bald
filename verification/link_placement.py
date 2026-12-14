"""Preserve the exact Rust placement evidence beside each executable."""

from pathlib import Path
import struct

from elf_facts import Elf
from static_elf_verification import require, section


def capture(work, snap):
    from link_dependencies import checksum

    data = (work / "cache").read_bytes()
    path = work / "cache.elf-replace"
    state = path.read_bytes() if path.exists() else b""
    # Rust's CacheEntryRecord table follows the header and NH keys.
    count, = struct.unpack_from("<Q", data, 16)
    for i in range(count):
        row = 248 + 1026 * 8 + 152 * i
        digest, = struct.unpack_from("<I", data, row + 84)
        off, size = struct.unpack_from("<QQ", data, row + 136)
        require(off + size <= len(data) and checksum(data[off:off+size]) == digest,
                "invalid patch blob checksum")
    if state:
        digest, = struct.unpack_from("<I", state, len(state) - 4)
        require(checksum(state[:-4]) == digest, "invalid replacement checksum")
    (snap / "cache").write_bytes(data)
    (snap / "replace").write_bytes(state)


def controls(trace, changed):
    # Feed the damaged records straight to the Lean reader. None of the
    # semantic checks below can rely on the preceding checksum checks.
    row = trace.links[0].split()
    root = Path(row[3])
    entry = section(Elf((root / "entry.o").read_bytes()), ".text")
    out = Elf(Path(row[1]).read_bytes())
    start = section(out, ".text")["offset"]
    job = struct.pack("<IIQ", entry["idx"], entry["size"], start)
    cache = root / "cache"
    data = bytearray(cache.read_bytes())
    require(data.count(job) == 1, "missing unique entry copy job")
    data[data.index(job) + 8] ^= 1
    changed(row, cache, data, "placement mismatch")

    for line in trace.layout[::2]:
        sites, metadata = line.split(" | ")
        body, jump = map(int, metadata.split()[:2])
        if not jump:
            continue
        row = next(link.split() for link in trace.links if link.split()[1] == sites.split()[0])
        side = Path(row[3]) / "replace"
        data = side.read_bytes()
        # These fixtures give the moved provider's .text section index 1.
        placed = struct.pack("<QQ", 1, body)
        require(placed in data, "missing replacement section")
        # The last such pair belongs to the section table after the names.
        index = data.rindex(placed) + 8
        image = Elf(Path(row[1]).read_bytes())
        public, = (p["vaddr"] + jump - p["offset"] for p in image.segments
                   if p["type"] == 1 and p["offset"] <= jump < p["offset"] + p["filesz"])
        name = data.index(struct.pack("<Q6sQ", 6, b"target", public)) + 8 + 6
        for offset, reason in ((8, "placement mismatch"),
                               (index, "inconsistent replacement section"),
                               (name + 24, "stale replacement symbol")):
            mutant = bytearray(data)
            mutant[offset] ^= 1
            changed(row, side, mutant, reason)
        print("Lean rejected stale copy, generation, section and body records.", flush=True)
        return
    raise ValueError("no moved forwarding entry for placement controls")
