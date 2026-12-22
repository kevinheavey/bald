"""Retain an over-aligned NOBITS slot and check its actual live extent."""
import struct
import subprocess

from link_history import Elf, History, Trace, assemble, require, symbols


ALIGN = 131072


def execute(path):
    path.chmod(0o700)
    require(subprocess.check_output([path], timeout=5) == struct.pack("<6Q", *([41] * 6)),
            "uninitialized BSS byte")


def zero_load(elf):
    [index] = [i for i, seg in enumerate(elf.segments) if seg["type"] == 1 and not seg["filesz"]]
    return index, elf.segments[index]


def beyond_eof(root, trace, dest, replay, size):
    # Extend the anonymous prefix only. Its least congruent p_offset
    # lies beyond EOF. The same address must still justify this load.
    data = bytearray((dest / "1.retained").read_bytes())
    elf = Elf(data)
    index, seg = zero_load(elf)
    pos = elf.phoff + elf.phentsize * index
    prefix = ALIGN // 2
    start = seg["vaddr"] - prefix
    offset = start % ALIGN
    require(len(data) < offset, "expected a file shorter than the BSS offset")
    candidate = root / "past"
    line = trace.links[1].split()
    line[1] = str(candidate)
    edits = [trace.links[0], " ".join(line)]
    for end in (seg["memsz"], size):
        struct.pack_into("<6Q", data, pos+8, offset, start, start, 0, prefix+end, ALIGN)
        candidate.write_bytes(data)
        replay(root / f"end-{end}", edits)
        execute(candidate)
    for field, value, why in [(48, 2*ALIGN, "unmapped image"),
                              (8, offset+ALIGN, "unmapped image"),
                              (40, prefix+size-1, "unmapped zero-fill contribution")]:
        bad = data.copy()
        struct.pack_into("<Q", bad, pos+field, value)
        candidate.write_bytes(bad)
        replay(root / f"bad-{field}", edits, reject=why)


def wide(root, linker, replay):
    root.mkdir()
    trace = Trace(root / "trace")
    h = History(root / "native", linker, trace)
    sizes = (5, 19, 7, 7)
    for i, size in enumerate(sizes):
        assemble(h.work, "large", f"""
            .globl target
            .type target,@function
            target:
                movzbl spare+{size-1}(%rip),%eax
                add spare(%rip),%eax
                add $41,%eax
                ret
            .size target,.-target
            .section .bss.spare,"aw",@nobits
            .balign {ALIGN}
            .globl spare
            spare: .zero {size}
            .size spare,.-spare
        """)
        h.step("aligned BSS", 41, ("large.o",), routes=("null",) if i == 3 else ())
    dest = root / "results"
    rows = replay(dest, trace.links)
    anchors = set()
    for i, size in enumerate(sizes):
        require(rows[i][0] == "reserved" and (i == 0 or int(rows[i][1]) > 0), rows[i])
        for name, extent in [("retained", 32), ("fresh", size)]:
            path = dest / f"{i}.{name}"
            elf = Elf(path.read_bytes())
            sym = symbols(elf)["spare"]
            _, seg = zero_load(elf)
            require(sym["value"] == seg["vaddr"] and sym["value"] % ALIGN == 0 and
                    sym["size"] == size and seg["memsz"] == extent and seg["flags"] == 6, (sym, seg))
            if name == "retained":
                anchors.add(sym["value"])
            execute(path)
    require(len(anchors) == 1 and rows[-1][3] == "0", "BSS moved or retry issued stores")
    beyond_eof(root, trace, dest, replay, sizes[1])
    print("Retained four aligned BSS edits and checked both live and reserved load limits.")
