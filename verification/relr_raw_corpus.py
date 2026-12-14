#!/usr/bin/env python3
"""Compare raw ELF links across edits, failed links and exact input reversals.

The histories supply only object directories, image paths and event kinds.
Linux execution separately checks the assembled values, including PC-relative
references in an unchanged input. Never execute a negative control.
"""

import argparse
from collections import Counter
import os
from pathlib import Path
import struct
import subprocess
import tempfile

from relr_corpus import SYMBOLS, anchor, entry, snapshot
from relr_images import LANES, LOADER, assemble, require
from relr_raw_controls import controls

SLOTS = 11
OBJECTS = ["entry.o", *(name + ".o" for name in LANES)]
CHECK = Path(__file__).with_name("RelrRawCheck.lean")
REVISIONS = Path(__file__).with_name("RelrRevisionExamples.lean")


def cycle():
    # Join all length-one and length-two Lyndon words over the five roles.
    # A linear de Bruijn sequence visits every ordered role pair exactly once.
    roles = []
    for i in range(5):
        roles.append(i)
        for j in range(i + 1, 5):
            roles.extend((i, j))
    roles.append(0)
    require(len(roles) == 26 and len(set(zip(roles, roles[1:]))) == 25, "missing role transition")
    # Start without a packed table, create it for the walk and revert the
    # complete object set to the first two revisions, preserving the cache.
    return [0, *roles, 0, roles[0]]


def lane(name, role, revision, width, definitions):
    # Even and odd sites use different dynamic tables. Keep the section
    # length and alignment unchanged as the array crosses the parity line.
    prefix = (2, 0, 6, 1, 7)[role]
    lines = [*definitions, ".data", ".p2align 3", f".fill {prefix},1,29",
             f".globl {name}", name + ":"]
    word = ".quad" if width == 8 else ".long"
    sign = 1 << (width * 8 - 1)
    fields = []
    for i in range(SLOTS):
        if role == 0 or (role in (2, 4) and i % 3 == 1):
            value = (0xF123456789ABCDEF - i - revision * 19) % (2 * sign)
            lines.append(f"{word} {value}")
            fields.append((None, value))
        else:
            index = (i + revision) % 3
            delta = (-sign, sign - 1, -1, 0, 1, -1025, 71 * revision + i)[i % 7]
            lines.append(f"{word} {SYMBOLS[index]}{delta:+d}")
            fields.append((index, delta))
    lines.extend([f".size {name}, . - {name}", f".fill {8 - prefix},1,23"])
    return "\n".join(lines), fields


def revision(directory, width, n, role):
    directory.mkdir()
    entry(directory, width, SLOTS)
    definitions, offsets = anchor("binding", n)
    # The north lane changes both definitions and their users. The
    # last lane has unchanged bytes throughout the walk and reads all three.
    roles = (1, role, 4 - role, 3) if n else (0, 0, 0, 0)
    fields = [(2, -29)]
    for name, shape in zip(LANES, roles, strict=True):
        code, recipes = lane(name, shape, 0 if name == "west" else n,
                             width, definitions if name == "north" else [])
        assemble(directory, name, code, width)
        fields.extend(recipes)
    return [(index is None, value if index is None else offsets[index] + value)
            for index, value in fields]


def execute(path, fields):
    run = subprocess.run([path], capture_output=True, check=True, timeout=15)
    runtime, *words = struct.unpack(f"<{1 + len(fields)}Q", run.stdout)
    for i, ((fixed, value), actual) in enumerate(zip(fields, words, strict=True)):
        expected = (value + (0 if fixed else runtime)) % (1 << 64)
        require(expected == actual, f"{path} slot {i}: got {actual} instead of {expected}")


def invoke(work, width, route, *, preserve=True, compact=False):
    warm = route == "published" and width == 8
    if route == "gnu":
        args = ["ld.bfd"]
    else:
        args = [str(work / ("ld.lld" if warm and preserve else "ld.bfd")), "--no-fork", "--stats", "--threads=1",
                "--incremental" if warm else "--no-incremental"]
    if width == 4:
        args.extend(["-m", "elf_i386"])
    if compact:
        # The Lean edit replay re-materializes every byte at every step.
        # Avoid alignment gaps in these small reference images.
        args.extend(["-z", "noseparate-code"])
    if route != "plain":
        args.extend(["-z", "pack-relative-relocs"])
    loader = LOADER if width == 8 else "/lib/ld-linux.so.2"
    # Rotate link order independently of the fixed logical source order.
    # One route sees the entry contribution last.
    rotation = ("published", "plain", "gnu", "packed").index(route)
    objects = OBJECTS[rotation:] + OBJECTS[:rotation]
    args.extend(["-pie", "--dynamic-linker", loader, "--eh-frame-hdr", "--build-id=none",
                 "-e", "entry", *objects, "-o", route])
    env = dict(os.environ, BALD_CACHE=str(work / "cache") if warm else "0",
               BALD_INTERNAL_REPLACE_SPACING="0", DEBUGINFOD_URLS="")
    return subprocess.run(args, cwd=work, capture_output=True, text=True, env=env, timeout=30)


# Edit one object under both failure policies, keeping the command line
# fixed. The last change fails when checking a PIE absolute relocation.
FAILURES = {
    0: (8, ".data\n.globl west\nwest: .quad missing_for_history", "missing_for_history"),
    1: (8, ".data\n.globl west,north\nwest: .quad 5\nnorth: .quad 7", "duplicate symbol: north"),
    8: (4, ".data\n.globl west\nwest: .long 3", "ELFCLASS32"),
    16: (8, '.section .tdata,"awT",@progbits\n.globl west\nwest: .quad 7', "mismatches non-TLS"),
    27: (8, ".data\n.globl west\nwest: .long target", "R_X86_64_32"),
}


def fail(work, n, *, preserve):
    width, code, reason = FAILURES[n]
    assemble(work, "west", code, width)
    run = invoke(work, 8, "published", preserve=preserve)
    require(run.returncode > 0 and reason in run.stderr, f"expected {reason}: {run.stderr}")


def withdrawal(out, linker, n, source, fields, emit):
    # GNU ld policy deliberately retires the output after an error.
    # Keep the directory, with its absent output, until the Lean check.
    work = out / f"withdraw-{n}"
    work.mkdir()
    (work / "ld.bfd").symlink_to(linker)
    for name in OBJECTS:
        (work / name).write_bytes((source / name).read_bytes())
    published = work / "published"
    previous = work / "previous.elf"
    fresh = work / "plain"
    for route in ("published", "plain"):
        run = invoke(work, 8, route, preserve=False)
        require(run.returncode == 0 and "replace-link:" not in run.stderr, run.stderr)
        execute(work / route, fields)
    snapshot(previous, published.read_bytes())
    emit("initial", source, previous, fresh)
    emit("reject-withdrawal", previous)
    fail(work, n, preserve=False)
    require(not published.exists(), f"{n}: GNU personality kept stale file")
    emit("withdrawn", published)
    emit("reject-orphan", previous)


def rejection(work, n, valid, fields, emit):
    # LLD policy preserves the published executable, including all bytes
    # outside the relocation tables and observed fields.
    before = (work / "published").read_bytes()
    fail(work, n, preserve=True)
    after = (work / "published").read_bytes()
    require(before == after, f"failed link modified the previous image at step {n}")
    path = work / f"refused-{n}"
    snapshot(path, after)
    execute(work / "published", fields)
    emit("refused", path)
    # Put the valid input bytes back, keeping the output and cache in place.
    (work / "west.o").write_bytes((valid / "west.o").read_bytes())


def history(root, linker, width, emit):
    work = root / f"elf{width * 8}"
    work.mkdir()
    (work / "ld.lld").symlink_to(linker)
    (work / "ld.bfd").symlink_to(linker)
    roles = cycle()
    revisions = {}
    images = []
    withdrawals = []
    totals = Counter()
    for step, role in enumerate(roles):
        n = step if step < len(roles) - 2 else step - (len(roles) - 2)
        source = work / f"inputs-{n}"
        if n not in revisions:
            revisions[n] = revision(source, width, n, role)
        fields = revisions[n]
        for name in OBJECTS:
            path = work / name
            data = (source / name).read_bytes()
            if not path.exists() or path.read_bytes() != data:
                path.write_bytes(data)
        files = []
        for route in ("published", "plain", "gnu", "packed"):
            run = invoke(work, width, route)
            require(run.returncode == 0, f"{work} step {step} {route}: {run.stderr}")
            if route == "published":
                mode = "initial"
                if width == 8 and step == 1:
                    require("a relative relocation needs the packed table" in run.stderr, run.stderr)
                    mode = "fallback"
                elif width == 8 and step > 1:
                    mode = "replaced"
                require(("replace-link:" in run.stderr) == (mode == "replaced"),
                        f"{work} step {step} expected {mode}\n{run.stderr}")
            binary = work / route
            if width == 8:
                execute(binary, fields)
            output = work / f"{step}-{route}.elf"
            snapshot(output, binary.read_bytes())
            files.append(output)
        require(all((work / name).read_bytes() == (source / name).read_bytes() for name in OBJECTS),
                "link changed input bytes")
        images.append((source, *files))
        emit(mode, *images[-1])
        totals[mode] += 1
        if width == 8 and step in FAILURES:
            rejection(work, step, source, fields, emit)
            totals["refused"] += 1
            withdrawals.append((step, source, fields))
    print(f"ELF{width * 8} raw histories {dict(totals)}", flush=True)
    controls(images, width, lane, emit)
    for step, source, fields in withdrawals:
        withdrawal(work, linker, step, source, fields, emit)


def fixed(out, linker):
    # These images also serve as a separate test of the source-derived
    # patch generator. Keep field positions, constants, definition spacing,
    # and table capacities fixed. Each mask names which of the eight
    # pointer recipes to refresh. The second zero is a genuine no-op.
    masks = (0, 0x01, 0xFC, 0xFF, 0, 0xC0, 0x29, 0x55)
    versions = [0] * 8
    out.mkdir()
    args = []
    definitions, offsets = anchor("binding", 0)
    for i, mask in enumerate(masks):
        source = out / str(i)
        source.mkdir()
        entry(source, 8, 3)
        fields = [(False, offsets[2] - 29)]
        for j, name in enumerate(LANES):
            lines = list(definitions) if j == 0 else []
            prefix = (0, 2, 4, 1)[j]
            lines.extend([".data", ".p2align 3", f".fill {prefix},1,19", f".globl {name}", name + ":"])
            for k in range(2):
                bit = 2 * j + k
                if mask & (1 << bit):
                    versions[bit] = i
                v = versions[bit]
                target = (v + j + k) % len(SYMBOLS)
                value = (-1 if (v + k) % 2 else 1) * (1 + 257 * v + 13 * j + k)
                lines.append(f".quad {SYMBOLS[target]}{value:+d}")
                fields.append((False, offsets[target] + value))
            lines.extend([f".quad {0x600D + j}", f".size {name}, . - {name}"])
            fields.append((True, 0x600D + j))
            assemble(source, name, "\n".join(lines), 8)
        (source / "ld.bfd").symlink_to(linker)
        run = invoke(source, 8, "packed", compact=True)
        require(run.returncode == 0, run.stderr)
        image = out / f"{i}.elf"
        (source / "packed").rename(image)
        execute(image, fields)
        args.extend([image, source])
    return args


def corpus(out, linker):
    require(not any(c in str(out) for c in "|\r\n"), "invalid batch path")
    batch = out / "events"
    counts = Counter()
    with batch.open("w") as stream:
        def emit(mode, *args):
            counts[mode] += 1
            print(mode, *args, sep="|", file=stream)

        for width in (8, 4):
            history(out, linker, width, emit)
    require(counts["refused"] == counts["withdrawn"] == len(FAILURES), "missing failure policy")
    require(counts["fallback"] == 1 and counts["replaced"] == 27, "missing replacement history")
    print(dict(counts), flush=True)
    lean = ["lean", "-DwarningAsError=true", "--run"]
    subprocess.run([*lean, CHECK, batch], check=True, timeout=180)
    subprocess.run([*lean, REVISIONS, *fixed(out / "fixed", linker)], check=True, timeout=180)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", required=True, type=Path)
    options = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="bald-raw-") as directory:
        corpus(Path(directory).resolve(), options.linker.resolve(strict=True))


if __name__ == "__main__":
    main()
