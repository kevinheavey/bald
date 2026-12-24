#!/usr/bin/env -S python3 -I
"""Link firmware with a reference linker and with Bald, and compare the images.

Stands in for a project's own linker, so that the project's build checks each
of its links:

    ln -s /repo/scripts/difftest-firmware-ld.py TOOLCHAIN/bin/ld     # after moving the
    ln -s REAL_LD TOOLCHAIN/bin/ld.reference                # reference aside

`ld.reference` and `ld.candidate` (Bald, named for its mode: a link to a
symlink `ld.bfd` or `ld.lld`) are looked up beside the name this script was run
by. The candidate's output is the one the build goes on with, unless a file
`ld.keep-reference` is there too; the other gets the suffix `.reference` or
`.candidate`. A difference adds a JSON line to `ld.findings` in that directory,
with the command and its working directory.

    difftest-firmware-ld.py --compare A B    prints the differences of two images
"""

import json
import os
import re
import shutil
import struct
import subprocess
import sys
from pathlib import Path

SHF_ALLOC = 2
SHT_NOBITS = 8
LIMIT = 40


class Elf:
    """The parts of an ELF file that a loader, objcopy or nm would use."""

    def __init__(self, path):
        self.data = data = Path(path).read_bytes()
        if data[:4] != b"\x7fELF":
            raise ValueError("not ELF")
        wide = data[4] == 2
        end = "<" if data[5] == 1 else ">"
        head = struct.unpack_from(end + ("HHIQQQIHHHHHH" if wide else "HHIIIIIHHHHHH"), data, 16)
        self.type, self.machine, _, self.entry, phoff, shoff, self.flags = head[:7]
        phsize, phnum, shsize, shnum, shstrndx = head[8:]
        self.loads = []
        for i in range(phnum):
            if wide:
                kind, flags, off, vaddr, paddr, filesz, memsz, _ = struct.unpack_from(
                    end + "IIQQQQQQ", data, phoff + i * phsize)
            else:
                kind, off, vaddr, paddr, filesz, memsz, flags, _ = struct.unpack_from(
                    end + "IIIIIIII", data, phoff + i * phsize)
            if kind == 1 and memsz:
                self.loads.append((off, vaddr, paddr, filesz, memsz, flags))
        raw = [struct.unpack_from(end + ("IIQQQQIIQQ" if wide else "IIIIIIIIII"), data, shoff + i * shsize)
               for i in range(shnum)]
        names = raw[shstrndx][4] if raw else 0
        self.sections = [(self._name(names + s[0]), *s[1:]) for s in raw]
        self.symbols = {}
        for section in self.sections:
            if section[1] != 2:
                continue
            strings = self.sections[section[6]][4]
            for at in range(section[4], section[4] + section[5], section[9]):
                if wide:
                    name, info, other, shndx, value, size = struct.unpack_from(end + "IBBHQQ", data, at)
                else:
                    name, value, size, info, other, shndx = struct.unpack_from(end + "IIIBBH", data, at)
                if info >> 4 and shndx:
                    self.symbols[self._name(strings + name)] = (value, size, info & 15, info >> 4, other & 3)

    def _name(self, at):
        return self.data[at:self.data.index(b"\0", at)].decode(errors="replace")

    def lma(self, addr, size, nobits):
        for _, vaddr, paddr, filesz, memsz, _ in self.loads:
            if vaddr <= addr and addr + size <= vaddr + (memsz if nobits else filesz):
                return paddr + addr - vaddr
        return None

    def allocated(self):
        """name -> address, load address, size, is it NOBITS, flags"""
        found = {}
        for name, kind, flags, addr, _, size, _, _, _, _ in self.sections:
            if flags & SHF_ALLOC and size:
                nobits = kind == SHT_NOBITS
                found[name] = (addr, None if nobits else self.lma(addr, size, False), size, nobits, flags & 7)
        return found

    def loaded(self):
        """The bytes objcopy -O binary would write, by load address."""
        parts = []
        for _, kind, flags, addr, off, size, _, _, _, _ in self.sections:
            if flags & SHF_ALLOC and size and kind != SHT_NOBITS:
                at = self.lma(addr, size, False)
                parts.append((addr if at is None else at, self.data[off:off + size]))
        return sorted(parts)


def hexes(values):
    return [hex(v) if isinstance(v, int) and not isinstance(v, bool) else v for v in values]


def different_bytes(a, b):
    """Differences of the loaded bytes, unless the sections already differ."""
    out = []
    for (at, x), (to, y) in zip(a.loaded(), b.loaded()):
        if at != to or len(x) != len(y) or x == y:
            continue
        where = [i for i in range(len(x)) if x[i] != y[i]]
        i = where[0] & ~3
        out.append(f"bytes at load address {at + i:#x}: {x[i:i + 16].hex()} / {y[i:i + 16].hex()}"
                   f" ({len(where)} bytes in {at:#x}+{len(x):#x})")
    return out


def compare(reference, candidate):
    a, b = Elf(reference), Elf(candidate)
    out = []
    for field in ("type", "machine", "entry", "flags"):
        x, y = getattr(a, field), getattr(b, field)
        if x != y:
            out.append(f"header {field}: {x:#x} / {y:#x}")
    for what, x, y in (("section", a.allocated(), b.allocated()), ("symbol", a.symbols, b.symbols)):
        if a.type == 1 and what == "symbol":
            x, y = ({n: v[2:] for n, v in s.items()} for s in (x, y))
        for name in list(x) + [n for n in y if n not in x]:
            if x.get(name) != y.get(name):
                out.append(f"{what} {name}: {hexes(x.get(name, ['none']))} / {hexes(y.get(name, ['none']))}")
    if a.type != 1:
        out += different_bytes(a, b)
    return out


def operand(args, names):
    """The value of the last of an option's spellings (-o X, -oX, -Map=X)."""
    found = None
    for i, arg in enumerate(args):
        for name in names:
            if arg == name and i + 1 < len(args):
                found = args[i + 1]
            elif arg.startswith(name + "=") or (name == "-o" and re.match(r"-o[^=\-]", arg)):
                found = arg[len(name):].lstrip("=")
    return found


def expanded(args):
    out = []
    for arg in args:
        if arg.startswith("@") and os.path.isfile(arg[1:]):
            out += expanded(Path(arg[1:]).read_text().split())
        else:
            out.append(arg)
    return out


def main():
    if sys.argv[1:2] == ["--compare"]:
        found = compare(*sys.argv[2:4])
        print("\n".join(found) or "same")
        return bool(found)
    home = Path(sys.argv[0]).absolute().parent
    if not (home / "ld.reference").exists():
        home = Path(shutil.which(sys.argv[0])).absolute().parent
    args = sys.argv[1:]
    # Bald's mode comes from the name it is run by, and its default emulation
    # from the directory: TARGET/bin/ld.bfd is TARGET's linker.
    link = os.readlink(home / "ld.candidate")
    bald, name = str(Path(link).resolve()), str(home / Path(link).name)
    words = expanded(args)
    output = operand(words, ["-o", "--output"])
    if output is None or not os.path.splitext(output)[0] or output == "/dev/null":
        return subprocess.run([name, *args], executable=bald).returncode
    maps = operand(words, ["-Map", "--Map"])
    files = [f for f in (output, maps) if f and f != "-"]
    keep_reference = (home / "ld.keep-reference").exists()

    def run(linker, suffix, program=None):
        for file in files:
            Path(file).unlink(missing_ok=True)
        done = subprocess.run([program or linker, *args], executable=linker, capture_output=True, text=True, errors="replace")
        for file in files:
            if suffix and os.path.exists(file):
                os.replace(file, file + suffix)
        return done

    if keep_reference:
        candidate = run(bald, ".candidate", name)
        reference = run(str(home / "ld.reference"), "")
    else:
        reference = run(str(home / "ld.reference"), ".reference")
        candidate = run(bald, "", name)
    pair = (output, output + ".candidate") if keep_reference else (output + ".reference", output)
    found = []
    if reference.returncode != candidate.returncode:
        found.append(f"exit status: {reference.returncode} / {candidate.returncode}")
    elif reference.returncode == 0:
        try:
            found += compare(*pair)
        except (ValueError, OSError, struct.error, IndexError) as error:
            if Path(pair[0]).read_bytes() != Path(pair[1]).read_bytes():
                found.append(f"files differ ({error})")
    if reference.stdout != candidate.stdout:
        found.append(f"stdout: {reference.stdout[-1500:]!r} / {candidate.stdout[-1500:]!r}")
    record = {"output": output, "cwd": os.getcwd(), "differences": found[:LIMIT], "count": len(found),
              "reference_stderr": reference.stderr[-1500:], "candidate_stderr": candidate.stderr[-1500:],
              "command": args}
    with open(home / "ld.findings", "a") as log:
        log.write(json.dumps(record) + "\n")
    done = reference if keep_reference else candidate
    sys.stdout.write(done.stdout)
    sys.stderr.write(done.stderr)
    return done.returncode


if __name__ == "__main__":
    sys.exit(main())
