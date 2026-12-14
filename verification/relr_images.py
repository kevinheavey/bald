#!/usr/bin/env python3
"""Link x86 PIE histories and emit manifests for Lean.

Each line gives the absolute path to a snapshot, the link mode, whether
DT_RELR should be present, the target symbol address and a flat sequence
of address, kind, value triples. Kinds 0, 1 and 2 denote a constant,
RELA (REL on i386) and RELR. Values are unsigned before adding bias. The
x86-64 binaries execute with the system interpreter. The optional i386
samples use fresh links only and need no 32-bit runtime.

Expectations come from assembly inputs and the addresses of their symbols.
This generator never decodes an output relocation table. The Lean checker
must discover every dynamic relocation independently from the file bytes.
"""

import argparse
from collections import Counter
from contextlib import ExitStack
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from elf_facts import Elf

LOADER = "/lib64/ld-linux-x86-64.so.2"
LANES = ("north", "east", "south", "west")
SHAPES = ("empty", "dense", "edges", "sparse", "alternating", "irregular")
CONSTANT = 0xFEDCBA9876543210


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def assemble(directory, name, text, width):
    source = text + '\n.section .note.GNU-stack,"",@progbits\n'
    subprocess.run(["as", f"--{width * 8}", "-o", name + ".o", "-"], input=source,
                   text=True, check=True, cwd=directory, timeout=15)


def entry(directory, width, count):
    if width == 4:
        assemble(directory, "entry", '''
.text
.globl entry
entry:
  mov $1,%eax
  xor %ebx,%ebx
  int $0x80
.section .rodata,"a"
.globl target
.hidden target
target: .fill 512,1,9
.data
.p2align 3
.byte 91
.globl odd
odd: .long target-29
''', width)
        return

    # Report a PC-relative reference first. It needs no dynamic relocation.
    # Each following write reports the actual post-loader pointer words.
    lines = [".text", ".globl entry", "entry:", ".cfi_startproc",
             "lea target(%rip),%rax", "push %rax", "mov $1,%edi"]
    reports = [("(%rsp)", 1), ("odd(%rip)", 1)]
    reports.extend((name + "(%rip)", count) for name in LANES)
    for address, length in reports:
        lines.extend([f"lea {address},%rsi", f"mov ${8 * length},%edx", "mov $1,%eax", "syscall"])
    lines.extend(["mov $60,%eax", "xor %edi,%edi", "syscall", ".cfi_endproc",
                  '.section .rodata,"a"', ".fill 128,1,7", ".globl target", ".hidden target",
                  "target: .fill 512,1,9", ".data", ".p2align 3", ".byte 91",
                  ".globl odd", "odd: .quad target-29"])
    assemble(directory, "entry", "\n".join(lines), width)


def lane(directory, index, shape, width, count):
    # Fixed-size inputs gain and lose literal resets, full bitmaps, their
    # first or last bit, or the beginning of a second window.
    name = LANES[index]
    lines = [".data", ".p2align 3", f".fill {2 * index},1,93", f".globl {name}", name + ":"]
    directive = ".long" if width == 4 else ".quad"
    sign = 1 << (8 * width - 1)
    span = width * 8 - 1
    values = []
    for i in range(count):
        active = {
            "empty": False,
            "dense": True,
            "edges": i in (0, 1, span - 1, span, span + 1, span + 2, count - 1),
            "sparse": i in (2, count - 2),
            "alternating": (i + index) % 2 == 0,
            "irregular": (i * i + 19 * i + index) % 23 < 7,
        }[shape]
        if active:
            # Change addends at surviving sites too. Exercise negative
            # relative offsets and both boundaries of signed addends.
            delta = (-sign, sign - 1, -524288, -1, 0, 1,
                     11 * i + 13 * index + SHAPES.index(shape))[i % 7]
            lines.append(f"{directive} target{delta:+d}")
            values.append(delta)
        else:
            lines.append(f"{directive} {CONSTANT % (2 * sign)}")
            values.append(None)
    assemble(directory, name, "\n".join(lines), width)
    return values


def states(quick):
    # One changed pair of objects per step. Visit every shape pair in
    # alternating directions, then empty and repopulate the packed table.
    if quick:
        return [("empty", "empty"), ("empty", "dense"), ("edges", "dense"),
                ("edges", "empty"), ("empty", "empty"), ("dense", "empty")]
    pairs = [(a, b) for i, a in enumerate(SHAPES)
             for b in (reversed(SHAPES) if i % 2 else SHAPES)]
    return pairs + [("empty", "empty"), ("dense", "empty")]


def link(directory, packed, step, route, width):
    fresh = route != "warm"
    executable = "fresh" if fresh else "incremental"
    if route == "gnu":
        args = ["ld.bfd"]
    else:
        args = [str(directory / "ld.bfd"), "--no-fork", "--threads=1", "--stats",
                "--no-incremental" if fresh else "--incremental"]
    if width == 4:
        args.extend(["-m", "elf_i386"])
    if packed:
        args.extend(["-z", "pack-relative-relocs"])
    loader = LOADER if width == 8 else "/lib/ld-linux.so.2"
    args.extend(["-pie", "--dynamic-linker", loader, "--eh-frame-hdr", "--build-id=none",
                 "-e", "entry", "entry.o", *(name + ".o" for name in LANES), "-o", executable])
    # Match the repository test profile. Refusals or slow links must
    # not make the next edit skip its attempted replacement.
    env = dict(os.environ, BALD_CACHE="0" if fresh else str(directory / "cache"),
               BALD_INTERNAL_REPLACE_SPACING="0", DEBUGINFOD_URLS="")
    run = subprocess.run(args, cwd=directory, capture_output=True, text=True, env=env, timeout=30)
    require(run.returncode == 0, run.stderr)
    if fresh:
        mode = "fresh"
    elif step == 0:
        mode = "initial"
    elif packed and step == 1:
        mode = "fallback"
        require("a relative relocation needs the packed table" in run.stderr, run.stderr)
    else:
        mode = "replaced"
    require(("replace-link:" in run.stderr) == (mode == "replaced"), f"expected {mode}\n{run.stderr}")
    return directory / executable, mode


def check(binary, snapshot, slots, packed, present, width):
    mask = (1 << (width * 8)) - 1
    image = Elf(binary.read_bytes())
    symtab, = [section for section in image.sections if section["type"] == 2]
    symbols = {sym["name"]: sym["value"] for sym in image.symbols(symtab)}
    require(symbols["odd"] % 2 == 1, "lost odd control word")
    require([symbols[name] % 8 for name in LANES] == [0, 2, 4, 6], "changed input residues")
    require(any(s["name"] == ".relr.dyn" for s in image.sections) == present, "unexpected RELR section")

    fields = [(symbols["odd"], -29)]
    for name in LANES:
        fields.extend((symbols[name] + i * width, delta) for i, delta in enumerate(slots[name]))
    if width == 8:
        output = subprocess.run([binary], capture_output=True, check=True, timeout=10).stdout
        words = struct.unpack(f"<{1 + len(fields)}Q", output)
        target, loaded = words[0], words[1:]
    else:
        # Both REL and RELR use implicit addends on i386. Check the input
        # data via section headers without relying on the loader's segments.
        data, = [s for s in image.sections if s["name"] == ".data"]
        target = symbols["target"]
        raw = image.body(data)
        loaded = []
        for place, _ in fields:
            offset = place - data["addr"]
            require(0 <= offset <= len(raw) - 4, "i386 field outside .data")
            loaded.append(struct.unpack_from("<I", raw, offset)[0])
    triples = []
    normalized = []
    for actual, (place, delta) in zip(loaded, fields, strict=True):
        if delta is None:
            expected = value = CONSTANT & mask
            kind = 0
        else:
            expected = (target + delta) & mask
            value = (symbols["target"] + delta) & mask
            kind = 2 if packed and place % 2 == 0 else 1
        require(actual == expected, f"field {place:#x} was {actual:#x}, expected {expected:#x}")
        triples.append((place, kind, value))
        normalized.append(actual if kind == 0 else (actual - target) & mask)
    # Publish a separate, immutable snapshot. The next replacement must
    # acquire an exclusive lease on the original output.
    # Leave the large all-zero patch reserves sparse.
    zero = bytes(4096)
    with snapshot.open("wb") as f:
        for at in range(0, len(image.data), len(zero)):
            chunk = image.data[at:at + len(zero)]
            if chunk == zero:
                f.seek(len(zero), os.SEEK_CUR)
            else:
                f.write(chunk)
        f.truncate()
    require(all(a[0] + width <= b[0] for a, b in zip(triples, triples[1:])), "overlapping fields")
    return symbols["target"], triples, normalized


def generate(linker, out, quick, width, streams, count):
    out.mkdir(parents=True, exist_ok=True)
    require(not any(c in str(out) for c in "|\r\n"), "invalid manifest path")
    counts = Counter()
    baseline = {}
    for packed in (False, True):
        with tempfile.TemporaryDirectory(prefix="bald-relr-") as work:
            directory = Path(work)
            (directory / "ld.bfd").symlink_to(linker)
            entry(directory, width, count)
            slots = {}
            previous = None
            for step, pair in enumerate(states(quick)):
                for index, name in enumerate(LANES):
                    side = index // 2
                    if previous is None or previous[side] != pair[side]:
                        slots[name] = lane(directory, index, pair[side], width, count)
                previous = pair
                for route, stream in streams.items():
                    case = f"elf{8 * width}-{'packed' if packed else 'plain'}-{step:02d}-{route}"
                    snapshot = out / (case + ".elf")
                    try:
                        binary, mode = link(directory, packed, step, route, width)
                        # Once created, incremental replacement retains the
                        # tags even when the packed table shrinks to zero.
                        present = packed and step != 0 and (route == "warm" or pair != ("empty", "empty"))
                        target, triples, normalized = check(binary, snapshot, slots, packed, present, width)
                        require(normalized == baseline.setdefault(step, normalized),
                                "different values across link modes")
                    except Exception as exc:
                        raise RuntimeError(f"{case} {pair} failed") from exc
                    fields = ",".join(str(n) for triple in triples for n in triple)
                    print(f"{snapshot}|{mode}|{int(present)}|{target}|{fields}", file=stream)
                    counts["gnu" if route == "gnu" else mode] += 1
    action = "Executed" if width == 8 else "Checked"
    print(f"{action} {counts.total()} ELF{8 * width} images with {dict(counts)}", file=sys.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--quick", action="store_true", help="run the six-state smoke history")
    parser.add_argument("--gnu-manifest", type=Path, help="also link x86-64 with GNU ld.bfd")
    parser.add_argument("--elf32-manifest", type=Path, help="also link i386 with Bald")
    parser.add_argument("--gnu32-manifest", type=Path, help="also link i386 with GNU ld.bfd")
    parser.add_argument("--stress", action="store_true", help="use 263 slots per lane instead of 70")
    args = parser.parse_args()
    count = 263 if args.stress else 70
    linker = args.linker.resolve(strict=True)
    with ExitStack() as files:
        streams64 = {"warm": sys.stdout, "clean": sys.stdout}
        streams32 = {}
        if args.gnu_manifest:
            streams64["gnu"] = files.enter_context(args.gnu_manifest.open("w"))
        if args.elf32_manifest:
            streams32["clean"] = files.enter_context(args.elf32_manifest.open("w"))
        if args.gnu32_manifest:
            streams32["gnu"] = files.enter_context(args.gnu32_manifest.open("w"))
        generate(linker, args.out.resolve(), args.quick, 8, streams64, count)
        if streams32:
            generate(linker, args.out.resolve(), args.quick, 4, streams32, count)


if __name__ == "__main__":
    main()
