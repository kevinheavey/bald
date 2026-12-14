#!/usr/bin/env python3
"""Run LinkResolveNative's independent symbol and liveness predictions on Bald."""
import argparse
from collections import Counter
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from elf_facts import Elf


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def table(elf):
    symtab, = (s for s in elf.sections if s["type"] == 2)
    return {s["name"]: s["value"] for s in elf.symbols(symtab) if s["shndx"]}


def word(elf, address):
    for s in elf.sections:
        off = address - s["addr"]
        if s["flags"] & 2 and 0 <= off and off + 8 <= s["size"]:
            return struct.unpack_from("<Q", elf.body(s), off)[0]
    raise ValueError(f"no word at {address:#x}")


def dynamic(elf, symbols, expected):
    # Check each actual pointer relocation, including the addend on local slots.
    relocs = {}
    for section in elf.sections:
        if section["type"] != 4 or not section["flags"] & 2:
            continue
        names = elf.symbols(elf.sections[section["link"]])
        for site, info, addend in struct.iter_unpack("<QQq", elf.body(section)):
            check(site not in relocs, f"duplicate relocation: {site}")
            relocs[site] = (info & 0xffffffff, names[info >> 32]["name"], addend)
    for n in range(16):
        site = symbols[f"slot{n}"]
        name = f"s{n}"
        want = (1, name, 0) if n in expected else (8, "", symbols[name])
        check(relocs.get(site) == want, f"{name} {relocs.get(site)} != {want}")


def link(work, objects, prediction):
    kind, *args = prediction.split()
    command = [str(work / "ld.lld"), "--no-fork", "--threads=1", "-o", "out"]
    if kind == "dynamic":
        command.append("-shared")
        if args[0] != "off":
            command.append("-" + args[0])
    else:
        command += ["-static", "-e", "_start"]
        if kind == "gc":
            command.append("--gc-sections")
    lazy = []
    for i, (role, body) in enumerate(objects):
        name = f"{i}.o"
        subprocess.run(["as", "--64", "-o", name, "-"], cwd=work, check=True, text=True,
                       input=body + '.section .note.GNU-stack,"",@progbits\n', timeout=15)
        (lazy if role == "archive" else command).append(name)
    if lazy:
        (work / "lib.a").unlink(missing_ok=True)
        subprocess.run(["ar", "rcs", "lib.a", *lazy], cwd=work, check=True, timeout=15)
        command.append("lib.a")
    (work / "out").unlink(missing_ok=True)
    proc = subprocess.run(command, cwd=work, timeout=15, text=True, capture_output=True)
    if kind in {"undefined", "duplicate"}:
        check(proc.returncode == 1 and kind in proc.stderr.lower() and "s1" in proc.stderr,
              f"wrong diagnostic {proc.returncode}: {proc.stderr}")
        return
    check(proc.returncode == 0, f"link failed: {proc.stderr}")
    elf = Elf((work / "out").read_bytes())
    symbols = table(elf)
    if kind == "dynamic":
        dynamic(elf, symbols, set(map(int, args[1:])))
        return
    if kind == "static":
        sep = args.index("/")
        for n, expected in enumerate(map(int, args[sep+1:])):
            ptr = word(elf, symbols["_start"] + 8*n)
            actual = word(elf, ptr) if ptr else 0
            check(actual == expected, f"winner marker {actual} != {expected}")
        args = args[:sep]
    actual = {int(k[1:]) for k in symbols if k.startswith("m") and k[1:].isdigit()}
    check(actual == set(map(int, args)), f"member or section mismatch {actual} vs {args}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        (work / "ld.lld").symlink_to(args.linker.resolve(strict=True))
        objects = []
        counts = Counter()
        for line in sys.stdin:
            if line.startswith("@obj "):
                role = line.split()[1]
                check(role in {"regular", "archive"}, role)
                objects.append([role, ""])
            elif line.startswith("@link "):
                prediction = line[6:].strip()
                try:
                    link(work, objects, prediction)
                except Exception as error:
                    raise ValueError(f"case {counts.total()+1}: {prediction}, {objects!r}") from error
                counts[prediction.split()[0]] += 1
                objects = []
            else:
                objects[-1][1] += line
        check(not objects and counts == dict(static=67, undefined=1, duplicate=10, gc=64, dynamic=5),
              f"incomplete case set {counts}")
        print(f"checked {counts.total()} Bald ELF links: {dict(counts)}")


if __name__ == "__main__":
    main()
