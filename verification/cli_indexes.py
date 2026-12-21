"""Independent driver-index specification built from the text vocabularies.

Use byte prefixes as states, with a mask per kind of match. Process each
depth in byte order. A base is free if no outgoing byte would reach an
occupied slot. The lowest free bit in the union of shifted occupancy
masks gives the first such base. No Rust source or build output is read.
"""

import argparse
from collections import defaultdict
from pathlib import Path


DRIVERS = ("elf", "macho", "coff", "mingw", "gnu")
ARITY = {0: 0, 1: 1, 2: 0, 3: 1, 6: 2, 7: 3, 8: 4}


def entries(directory: Path, drivers: tuple[str, ...]) -> dict[bytes, int]:
    words = {}
    for k, driver in enumerate(drivers):
        for line in (directory / f"{driver}.txt").read_bytes().splitlines():
            if line.startswith(b"#"):
                continue
            tag, name = line.split(b" ")
            if not name or not name.isascii() or (driver == "coff" and name.lower() != name):
                raise ValueError(line)
            kind = int(tag)
            slash = driver == "coff" and not name.startswith(b"--")
            values = words.get(name, 0)
            count = max(ARITY[kind], values >> 24)
            flags = values & 0xFFFFFF | 1 << k
            if kind in {2, 3} and not name.endswith(b"=" if slash else b":"):
                flags |= 1 << (8 + k)
            if kind in {1, 3} and not slash:
                flags |= 1 << (16 + k)
            words[name] = flags | count << 24
    if not words:
        raise ValueError("empty driver vocabulary")
    return words


def layout(words: dict[bytes, int]) -> list[int]:
    """One label per slot. No parent pointers are supplied to the proof."""
    children = defaultdict(set)
    for word in words:
        for i, byte in enumerate(word):
            children[word[:i]].add(byte)
    occupied = 1
    address = {b"": 0}
    base = {}
    for prefix in sorted(children, key=lambda p: (len(p), p)):
        excluded = 1
        for byte in children[prefix]:
            excluded |= occupied >> byte
        offset = (excluded ^ (excluded + 1)).bit_length() - 1
        base[prefix] = offset
        for byte in children[prefix]:
            slot = offset + byte
            address[prefix + bytes([byte])] = slot
            occupied |= 1 << slot
    if occupied.bit_length() >= 65535:
        raise ValueError("option trie exceeds the u16 parent range")
    labels = [0] * occupied.bit_length()
    for prefix, slot in address.items():
        key = int.from_bytes(b"\x01" + prefix, "big")
        labels[slot] = key << 48 | words.get(prefix, 0) << 16 | base.get(prefix, 0)
    return labels


def emit(directory: Path, driver: str) -> None:
    sources = ("elf", "macho", "mingw") if driver == "gnu" else (driver,)
    labels = layout(entries(directory, sources))
    name = driver.upper()
    print(f"namespace CliIndex.Declared.{name}")
    # Parent lookups are on the hot path of kernel reduction. Each
    # page has constant-width slots and can be read with two operations.
    page = 128
    widths = {}
    for offset in range(0, len(labels), page):
        data = labels[offset:offset + page]
        width = max(1, max(data).bit_length())
        widths[offset] = width
        bits = sum(label << (i * width) for i, label in enumerate(data))
        print(f"private def block{offset} : Nat := {hex(bits)}")

    def branch(lo: int, hi: int, indent: str) -> None:
        if hi - lo == 1:
            start = lo * page
            width = widths[start]
            print(f"{indent}(block{start} >>> ((i - {start}) * {width})) % {hex(1 << width)}")
            return
        mid = (lo + hi) // 2
        print(f"{indent}if i < {mid * page} then")
        branch(lo, mid, indent + "  ")
        print(f"{indent}else")
        branch(mid, hi, indent + "  ")

    print("def names (i : Nat) : Nat :=")
    branch(0, (len(labels) + page - 1) // page, "  ")
    parts = "\n".join(
        "  apply portions 1024\n  · as_aux_lemma => decide +kernel" for _ in range((len(labels)-1)//1024)
    )
    print(f"""
theorem checked : Checked names {len(labels)} CliIndex.{name} := by
  unfold CliIndex.{name}
  apply stored
  · decide +kernel
  · decide +kernel
  · decide +kernel
{parts}
  as_aux_lemma => decide +kernel

end CliIndex.Declared.{name}""")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("driver", choices=DRIVERS)
    args = parser.parse_args()
    print("""import CliIndexArray
import CliIndex

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
""")
    emit(args.directory, args.driver)


if __name__ == "__main__":
    main()
