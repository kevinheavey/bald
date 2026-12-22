"""Preserve the exact Rust placement evidence beside each executable."""

from pathlib import Path
import struct

from elf_facts import Elf
from static_elf_verification import require, section


def check_revision(cache, state):
    from link_dependencies import xxh3

    # An older side file can survive a full link. Only a matching generation
    # and output size contribute an identity to this fixture's cache.
    expected = 0
    if state and state[8:24] == cache[44:60] and state[24:32] == cache[120:128]:
        body = state[:-4]
        digest = xxh3(body, len(body))
        expected = (digest.high << 64 | digest.low) or 1
    require(int.from_bytes(cache[216:232], "little") == expected, "wrong placement revision")


def blobs(data, *, checked=True):
    from link_dependencies import checksum

    # Rust's CacheEntryRecord table follows the header and NH keys.
    count, = struct.unpack_from("<Q", data, 16)
    start = 248 + 1026 * 8
    require(start + count * 152 <= len(data), "invalid patch entry count")
    result = []
    for i in range(count):
        row = start + 152 * i
        key, n = struct.unpack_from("<QI", data, row)
        digest, = struct.unpack_from("<I", data, row + 84)
        off, size = struct.unpack_from("<QI", data, row + 136)
        require(key+n <= len(data) and off+size <= len(data), "invalid patch entry")
        blob = data[off:off+size]
        if checked:
            require(checksum(blob) == digest, "invalid patch blob checksum")
        result.append((data[key:key+n], row, off, blob))
    return result


def capture(work, snap):
    from link_dependencies import checksum

    data = (work / "cache").read_bytes()
    path = work / "cache.elf-replace"
    state = path.read_bytes() if path.exists() else b""
    blobs(data)
    if state:
        digest, = struct.unpack_from("<I", state, len(state) - 4)
        require(checksum(state[:-4]) == digest, "invalid replacement checksum")
    check_revision(data, state)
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
        cache = Path(row[3]) / "cache"
        header = bytearray(cache.read_bytes())
        header[216] ^= 1
        changed(row, cache, header, "invalid placement cache")
        header[232] ^= 1
        changed(row, cache, header, "replacement revision mismatch")
        side = Path(row[3]) / "replace"
        data = side.read_bytes()
        # Preserve both the complement and the folded checksum. The full
        # 128-bit identity check at capture must still distinguish the edit.
        header[220] ^= 1
        header[236] ^= 1
        try:
            check_revision(header, data)
        except ValueError as error:
            require(str(error) == "wrong placement revision", str(error))
        else:
            raise ValueError("accepted a different replacement revision with the same checksum")
        # These fixtures give the moved provider's .text section index 1.
        placed = struct.pack("<QQ", 1, body)
        require(placed in data, "missing replacement section")
        # The last such pair belongs to the section table after the names.
        index = data.rindex(placed) + 8
        image = Elf(Path(row[1]).read_bytes())
        public, = (p["vaddr"] + jump - p["offset"] for p in image.segments
                   if p["type"] == 1 and p["offset"] <= jump < p["offset"] + p["filesz"])
        name = data.index(struct.pack("<Q6sQ", 6, b"target", public)) + 8 + 6
        for offset, reason in ((8, "missing committed replacement state"),
                               (index, "inconsistent replacement section"),
                               (name + 24, "stale replacement symbol")):
            mutant = bytearray(data)
            mutant[offset] ^= 1
            changed(row, side, mutant, reason)
        print("Lean rejected stale copy, generation, section and body records.", flush=True)
        return
    raise ValueError("no moved forwarding entry for placement controls")
