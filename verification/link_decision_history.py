"""Reproduce the output comparison before the writer validates the patch."""
from pathlib import Path
import struct
import subprocess

import link_patch_forecast
from lean_replay import lean_command
from link_history import Elf, History, Trace, assemble, mapped, provider, require, section, symbols


# Place eight-byte and uneven gaps on both sides of relocation fields.
# .text always takes the ordinary window path if any gap differs.
REGIONS = (("many", "data", [1, 8, 3, 8, 13, 16, 2, 7, 9, 12]),
           ("pair", "data", [8, 7]), ("code", "text", [6, 8, 9]), ("plain", "data", [21]),
           ("adjacent", "data", [3, 0, 5]))


def body(sizes, mask):
    runs = []
    for i, size in enumerate(sizes):
        runs.append(bytes([31 + i + 64 * ((mask >> i) & 1)]) * size)
    return runs


def regions(work, masks):
    lines = []
    for (name, kind, sizes), mask in zip(REGIONS, masks, strict=True):
        flags = "ax" if kind == "text" else "aw"
        lines.append(f'.section .{kind}.{name},"{flags}",@progbits\n.globl {name}\n{name}:')
        runs = body(sizes, mask)
        lines.append("\n.quad target\n".join(f".fill {len(run)},1,{run[0]}" if run else "" for run in runs))
    assemble(work, "regions", "\n".join(lines))


def check_image(path, masks):
    elf = Elf(path.read_bytes())
    syms = symbols(elf)
    target = struct.pack("<Q", syms["target"]["value"])
    for (name, kind, sizes), mask in zip(REGIONS, masks, strict=True):
        want = target.join(body(sizes, mask))
        have = mapped(elf, syms[name]["value"], len(want), 5 if kind == "text" else 6)
        require(have == want, f"wrong {name} contents in {path}")


def exercise(h, observe=False):
    # Ordinary cache entries retain placements for comparison with
    # current output. --incremental stores section hashes instead.
    h.incremental_layout = False
    provider(h.work, "left", "strong", 19)
    last = (0,) * len(REGIONS)
    # The last changed range is a suffix. A truncated prefix of eight
    # writes would leave it stale on the ninth and tenth changes.
    # The adjacent quadwords merge into one window. Change just one of
    # its two gaps. Both must be copied, even when the other still matches.
    changes = [(0, 0, 0, 0, 0), (512, 0, 0, 0, 1), (639, 1, 0, 0, 0),
               (767, 0, 2, 0, 0), (1023, 2, 5, 1, 0), (0, 0, 7, 0, 0), (0, 3, 0, 0, 1)]
    counts = []
    for i, edits in enumerate(changes):
        masks = tuple(a ^ b for a, b in zip(last, edits, strict=True))
        regions(h.work, masks)
        if i and observe:
            (h.work / "observe-decisions").mkdir()
        args = ("left.o", "regions.o")
        if i:
            if i == 1 and observe:
                link_patch_forecast.controls(h, args)
            counts.append(link_patch_forecast.step(h, f"decision {i}", 19, args, routes=("patch",)))
        else:
            h.step("decision seed", 19, args, routes=("full",))
        for kind in ("out", "fresh"):
            check_image(h.work / kind, masks)
        if i and observe:
            snap = Path(h.trace.links[-1].split()[3])
            (h.work / "observe-decisions").rename(snap / "decisions")
        last = masks
    return counts


def record(snap, previous):
    obj = Elf((snap / "regions.o").read_bytes())
    image = Elf(previous)
    syms = symbols(image)
    folder = snap / "decisions"
    require(len(list(folder.iterdir())) == len(REGIONS), "missing or extra comparisons")
    program = bytearray(struct.pack("<QQ", len(previous), len(REGIONS)))
    tags = bytearray()
    counts = []
    for name, kind, sizes in REGIONS:
        sec = section(obj, f".{kind}.{name}")
        raw = (folder / str(sec["idx"])).read_bytes()
        index, offset, base, length, num, executable, choice, count = struct.unpack_from("<8Q", raw)
        require(index == sec["idx"] and offset == sec["offset"] and length == sec["size"] and
                executable == (kind == "text"), f"incorrect section identity for {name}")
        addr = syms[name]["value"]
        seg, = (p for p in image.segments if p["type"] == 1 and p["vaddr"] <= addr
                and addr + length <= p["vaddr"] + p["filesz"])
        require(base == seg["offset"] + addr - seg["vaddr"], "wrong output comparison address")
        source = raw[64:64+length]
        old = raw[64+length:64+2*length]
        require(source == obj.body(sec) and old == previous[base:base+length], "wrong comparison operands")
        end = 64 + 2*length
        windows = raw[end:end+16*num]
        pos = 0
        protected = []
        changed = []
        for i, size in enumerate(sizes):
            if source[pos:pos+size] != old[pos:pos+size]:
                changed.append((pos, pos+size, pos))
            pos += size
            if i+1 < len(sizes):
                if protected and protected[-1][1] == pos:
                    protected[-1] = (protected[-1][0], pos+8)
                else:
                    protected.append((pos, pos+8))
                pos += 8
        require(pos == length and list(struct.iter_unpack("<QQ", windows)) == protected,
                f"invalid protected ranges in {name}")
        copies = list(struct.iter_unpack("<QQQ", raw[end+16*num:]))
        require(len(copies) == count and copies == (changed if choice == 2 else []),
                f"invalid copy requests for {name}")
        require(choice <= 2, "invalid comparison tag")
        if name == "adjacent":
            require(num == 1 and choice == int(bool(changed)), "split adjacent windows")
        tags.append(executable * 3 + choice)
        counts.append(len(changed))
        program.extend(struct.pack("<QQQ", base, length, num) + source + windows)
    (snap / "comparison-inputs").write_bytes(program)
    (snap / "comparison-tags").write_bytes(tags)
    return list(zip(tags, counts, strict=True))


def controls(cmd, links):
    def reject(step, filename, edit, reason):
        path = Path(links[step].split()[3]) / filename
        initial = path.read_bytes()
        try:
            damaged = bytearray(initial)
            edit(damaged)
            path.write_bytes(damaged)
            result = subprocess.run(cmd, input="\n".join(links[:step+1]) + "\n", text=True, capture_output=True)
            require(result.returncode > 0 and reason in result.stderr, f"expected {reason}: {result}")
        finally:
            path.write_bytes(initial)

    def toggle(offset):
        def flip(data):
            data[offset] ^= 1
        return flip

    reject(1, "comparison-tags", toggle(1), "wrong comparison result")
    reject(1, "comparison-inputs", toggle(40), "wrong comparison writes")
    reject(2, "comparison-tags", lambda data: data.pop(), "missing comparison result")
    # A ninth differing run must discard the eight-entry prefix.
    reject(3, "comparison-tags", lambda data: data.__setitem__(0, 2), "wrong comparison result")
    cache = (Path(links[1].split()[3]) / "cache").read_bytes()
    first_blob, = struct.unpack_from("<Q", cache, 248 + 1026*8 + 136)
    reject(1, "cache", toggle(first_blob + 24), "invalid static placement header")


def decisions(root, linker, observed, compare):
    ordinary = Trace(root / "decision-images")
    counts = exercise(History(root / "decision-reference", linker, ordinary))
    baseline = root / "decision-manifest"
    baseline.write_text("\n".join(ordinary.links) + "\n")
    require(counts == exercise(observed, True) and all(counts), "inconsistent write predictions")
    print(f"Predicted {sum(counts)} writes before {len(counts)} ordinary edits, rejected four image and ten cache controls.", flush=True)
    links = observed.trace.links
    compare(links, baseline)
    cases = []
    for before, step in zip(links[:-1], links[1:], strict=True):
        cases.extend(record(Path(step.split()[3]), Path(before.split()[1]).read_bytes()))
    require({(0, 0), (1, 1), (2, 1), (2, 8), (1, 9), (1, 10), (3, 0), (4, 1)} <= set(cases),
            f"missing comparison branch: {cases}")
    cmd = [*lean_command("LinkObservedReplay"), "--decisions"]
    subprocess.run(cmd, input="\n".join(links) + "\n", text=True, check=True)
    controls(cmd, links)
    print(f"Verified {len(cases)} section comparisons, including 8 and 9 changed ranges", flush=True)
