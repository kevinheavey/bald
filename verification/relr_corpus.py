#!/usr/bin/env python3
"""Compare edited x86 PIEs with each other and with their source manifests.

Each state uses byte-identical objects for both packing modes. The GNU,
fresh Bald and replacement links at a step consume the same object bytes.
The Lean checker reads static input and dynamic output relocations.
"""

import argparse
from collections import Counter
from contextlib import ExitStack
from pathlib import Path
import struct
import subprocess
import tempfile

import relr_corpus_controls
from relr_images import LANES, Elf, assemble, link, require

CHECK = ["lean", "-DwarningAsError=true", "--run", str(Path(__file__).with_name("RelrImages.lean")), "objects"]
STEPS = 64
SYMBOLS = ("target", "pivot", "tail")
HISTORIES = ("parity", "windows", "resize", "binding")


def entry(directory, width, count):
    # This object never changes. The PC-relative instruction and the
    # residual relocation at odd must track changes to other objects.
    if width == 8:
        # The raw history changes west to TLS. LLD accepts an untyped
        # reference, so make the ordinary data access explicit.
        lines = [".text", ".globl entry", ".type west,@object", "entry: .cfi_startproc",
                 "lea target(%rip),%rax", "push %rax", "mov $1,%edi"]
        reports = [("(%rsp)", 1), ("odd(%rip)", 1)]
        reports.extend((f"{name}(%rip)", count) for name in LANES)
        for address, length in reports:
            lines.extend([f"lea {address},%rsi", f"mov ${8 * length},%edx", "mov $1,%eax", "syscall"])
        lines.extend(["mov $60,%eax", "xor %edi,%edi", "syscall", ".cfi_endproc"])
    else:
        lines = [".text", ".globl entry", "entry:", "mov $1,%eax", "xor %ebx,%ebx", "int $0x80"]
    word = ".quad" if width == 8 else ".long"
    lines.extend([".data", ".p2align 3", ".byte 19", ".globl odd", f"odd: {word} tail-29", ".size odd, . - odd"])
    assemble(directory, "entry", "\n".join(lines), width)


def anchor(suite, step):
    # Return both an assembler fragment and the source-level offsets from
    # the anchor. Changes inside a contribution also affect unchanged users.
    key = step if suite == "binding" else step // 8
    lead = 3 + 11 * key % 79
    split = 1 + 43 * key % 193
    distance = split + 1 + 73 * key % 187
    fragment = [
        '.section .rodata,"a"', ".p2align 4", f".fill {lead},1,11",
        ".globl target", ".hidden target", f"target: .fill {split},1,3",
        ".weak pivot", ".hidden pivot", f"pivot: .fill {distance - split},1,17",
        ".globl tail", f"tail: .fill {512 - lead - distance},1,29",
    ]
    return fragment, (0, split, distance)


def layout(suite, step, row):
    # Prefix and suffix total eight bytes, keeping the first three input
    # sections the same size even when the runtime labels move.
    if suite == "parity":
        skew = (step // 8 + row - 1) % 8 if row % 2 else (step + row) % 8
    elif suite == "windows":
        skew = (2 * row + (step // 16) * 2) % 8
    else:
        skew = (0, 1, 2, 4)[row]
    alignment = 3
    extra = 0
    if suite == "resize" and row == 3:
        alignment = 3 + step % 4
        extra = (31 * step % 64) * 32
    return skew, alignment, extra


def active(suite, step, row, i, span):
    if step == 0:
        return False
    if suite == "windows":
        # Each row has a direct start. Shift its next two addresses
        # independently across the last bit and first unencodable position.
        return i in (0, span - 3 + step % 8, 2 * span - 3 + step // 8)
    if suite == "parity":
        return True
    if suite == "resize":
        return (i + row) % 3 == 0 if step % 3 else (i + 2 * row) % 5 != 0
    # After the fallback three out of four inputs remain byte-for-byte
    # unchanged while weak and strong definitions move.
    return (i + row) % 5 < 3


def source(suite, step, row, count, width, definitions):
    name = LANES[row]
    prefix, alignment, extra = layout(suite, step, row)
    lines = list(definitions) if row == 0 else []
    lines.extend([".data", f".p2align {alignment}", f".fill {prefix + extra},1,21",
                  f".globl {name}", name + ":"])
    word = ".quad" if width == 8 else ".long"
    sign = 1 << (8 * width - 1)
    salt = 0 if suite == "binding" else step
    fields = []
    for i in range(count):
        if active(suite, step, row, i, 8 * width - 1):
            index = (i + row) % 3
            delta = (-sign, sign - 1, -8192, -1, 0, 1, salt + 37 * i)[i % 7]
            lines.append(f"{word} {SYMBOLS[index]}{delta:+d}")
            fields.append((index, delta))
        else:
            value = (0xFEEDBEEF12345678 - 17 * row - 83 * i - salt) % (2 * sign)
            lines.append(f"{word} {value}")
            fields.append((None, value))
    lines.extend([f".size {name}, . - {name}", f".fill {8 - prefix},1,23"])
    return "\n".join(lines), fields


def snapshot(path, data):
    # Replacement must regain an exclusive lease on its private output.
    # Leave unused whole pages of the large patch reserves sparse.
    zero = bytes(4096)
    with path.open("wb") as f:
        for at in range(0, len(data), len(zero)):
            chunk = data[at:at + len(zero)]
            if chunk == zero:
                f.seek(len(chunk), 1)
            else:
                f.write(chunk)
        f.truncate()


def inspect(binary, path, suite, step, width, slots, offsets, packed, mode):
    elf = Elf(binary.read_bytes())
    symtab, = [s for s in elf.sections if s["type"] == 2]
    symbols = {s["name"]: s["value"] for s in elf.symbols(symtab)}
    target = symbols["target"]
    require(tuple(symbols[name] - target for name in SYMBOLS) == offsets, "moved symbol definition")
    require(symbols["odd"] % 2 == 1, "lost odd control")
    fields = [(symbols["odd"], 2, -29)]
    for row, name in enumerate(LANES):
        prefix, alignment, extra = layout(suite, step, row)
        start = symbols[name]
        require((start - prefix - extra) % (1 << alignment) == 0, f"lost alignment for {name}")
        fields.extend((start + i * width, symbol, value) for i, (symbol, value) in enumerate(slots[row]))

    # ELF64 executes the image. Each value must agree with the source
    # *and* a separate PC-relative observation of the runtime anchor.
    if width == 8:
        output = subprocess.run([binary], check=True, capture_output=True, timeout=15).stdout
        runtime, *words = struct.unpack(f"<{1 + len(fields)}Q", output)
    else:
        # ELF32 REL and RELR both use implicit addends. Lean will find
        # the same fields from the load segments, without section names.
        data, = [s for s in elf.sections if s["name"] == ".data"]
        raw = elf.body(data)
        runtime = target
        words = []
        for address, _, _ in fields:
            offset = address - data["addr"]
            require(0 <= offset <= len(raw) - 4, "field outside .data")
            words.append(struct.unpack_from("<I", raw, offset)[0])

    triples = []
    mask = (1 << (8 * width)) - 1
    for actual, (address, index, delta) in zip(words, fields, strict=True):
        if index is None:
            kind = 0
            expected = value = delta
        else:
            displacement = offsets[index] + delta
            kind = 2 if packed and address % 2 == 0 else 1
            expected = (runtime + displacement) & mask
            value = (target + displacement) & mask
        require(actual == expected, f"word at {address:#x} was {actual:#x}, expected {expected:#x}")
        triples.append((address, kind, value))
    present = any(kind == 2 for _, kind, _ in triples) or (packed and mode == "replaced")
    require(any(s["name"] == ".relr.dyn" for s in elf.sections) == present, "unexpected RELR section")
    snapshot(path, elf.data)
    values = ",".join(str(n) for triple in triples for n in triple)
    reordered = any(a[0] > b[0] for a, b in zip(fields, fields[1:]))
    return f"{path}|{mode}|{int(present)}|{target}|{values}", reordered


def history(linker, suite, width, steps):
    count = 2 * (width * 8 - 1) + 5 if suite == "windows" else 17
    totals = Counter()
    moves = 0
    routes = ["warm", "clean", "gnu"] if width == 8 else ["clean", "gnu"]
    with tempfile.TemporaryDirectory(prefix="bald-corpus-") as work:
        out = Path(work).resolve()
        require(not any(c in str(out) for c in "|\r\n"), "invalid manifest path")
        bald, gnu = out / "bald", out / "gnu"
        with ExitStack() as files:
            streams = {k: files.enter_context(path.open("w")) for k, path in [(True, gnu), (False, bald)]}
            for packed in (False, True):
                directory = out / ("packed" if packed else "plain")
                directory.mkdir()
                (directory / "ld.bfd").symlink_to(linker)
                entry(directory, width, count)
                prior = {}
                for step in range(steps):
                    definitions, offsets = anchor(suite, step)
                    slots = []
                    for row, name in enumerate(LANES):
                        text, fields = source(suite, step, row, count, width, definitions)
                        if prior.get(name) != text:
                            assemble(directory, name, text, width)
                            prior[name] = text
                        slots.append(fields)
                    objects = out / f"input-{step}"
                    objects.mkdir(exist_ok=True)
                    for name in ("entry", *LANES):
                        obj = objects / (name + ".o")
                        contents = (directory / obj.name).read_bytes()
                        if packed:
                            require(obj.read_bytes() == contents, "different input bytes between packing modes")
                        else:
                            obj.write_bytes(contents)
                    for route in routes:
                        try:
                            binary, mode = link(directory, packed, step, route, width)
                            path = directory / f"{step}-{route}.elf"
                            line, moved = inspect(binary, path, suite, step, width, slots, offsets, packed, mode)
                            moves += moved
                            print(f"{line}|{objects}", file=streams[route == "gnu"])
                            totals["gnu" if route == "gnu" else mode] += 1
                        except Exception as exc:
                            raise RuntimeError(f"{suite} ELF{width * 8} step={step} packed={packed} {route}") from exc
        print(f"{suite} ELF{8 * width} {dict(totals)}, {moves} with reordered fields", flush=True)
        subprocess.run([*CHECK, str(steps), bald, gnu], check=True, timeout=300)
        if suite == "parity":
            relr_corpus_controls.verify(CHECK, bald, width)
    return totals.total()


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--linker", required=True, type=Path)
    args.add_argument("--history", choices=HISTORIES)
    args.add_argument("--quick", action="store_true", help="use four steps per history")
    options = args.parse_args()
    linker = options.linker.resolve(strict=True)
    suites = [options.history] if options.history else HISTORIES
    steps = 4 if options.quick else STEPS
    total = sum(history(linker, suite, width, steps) for suite in suites for width in (8, 4))
    print(f"Checked {total} linked files across {len(suites) * steps} source states")


if __name__ == "__main__":
    main()
