"""Check what Bald chooses against `Stages.Chosen.Fits`: files, libraries, definitions, exports and kept sections.

The choice comes from Bald itself: the files from `--trace`, the removed sections from `--print-gc-sections`, and the definition of a
name from its address in the symbol table and the section that the map has there. `--cref` is no help, since it ranks the definitions
again. The commands are those of slot_stage.py. Then the checker changes one choice at a time, which must be noticed.
"""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import struct
import subprocess
import tempfile

from link_reference_tools import require
import slot_stage


def loaded(line, folder):
    """The object that a line of the trace names, or none for an archive, a library or a script."""
    if match := re.fullmatch(r"\((.*)\)([^()]*)", line):
        return f"{match[1]}({match[2]})"
    if match := re.fullmatch(r"(.+)\(([^()]*)\)", line):
        if (folder/match[1]).is_file():
            return line
    head = (folder/line).read_bytes()[:18]
    return line if head[:4] == b"\x7fELF" and head[16] == 1 else None


def tables(data):
    """The symbols, exports and requests of a finished file."""
    text = lambda at: data[at:data.index(b"\0", at)].decode()
    at, = struct.unpack_from("<Q", data, 40)
    count, names = struct.unpack_from("<HH", data, 60)
    rows = [struct.unpack_from("<IIQQQQIIQQ", data, at+64*i) for i in range(count)]
    kind = lambda n: next((r for r in rows if r[1] == n), None)
    out = []
    heads, = struct.unpack_from("<Q", data, 32)
    for i in range(struct.unpack_from("<H", data, 56)[0]):
        if struct.unpack_from("<I", data, heads+56*i)[0] == 7:
            out.append(("template", struct.unpack_from("<Q", data, heads+56*i+16)[0]))
    symbols = lambda r: [struct.unpack_from("<IBBHQQ", data, r[4]+24*i) for i in range(1, r[5]//24)]
    if table := kind(2):
        found = [(text(rows[table[6]][4]+name), info, other, place, value, size) for name, info, other, place, value, size in symbols(table) if place]
        shared = {row[0] for row in found if row[1]//16}
        # A hidden name can be local here.
        for name, info, other, place, value, size in found:
            if name and info % 16 not in (3, 4) and (info//16 or name not in shared):
                out.append(("symbol", name, value, info % 16, place, other % 4, size))
    table = kind(11)
    if not table:
        return out
    if dynamic := kind(6):
        for i in range(dynamic[5]//16):
            tag, value = struct.unpack_from("<QQ", data, dynamic[4]+16*i)
            if tag in (1, 14):
                out.append(("library" if tag == 1 else "soname", text(rows[dynamic[6]][4]+value)))
    versions = {}
    if needs := kind(0x6ffffffe):
        at = needs[4]
        for _ in range(needs[7]):
            _, number, file, aux, following = struct.unpack_from("<HHIII", data, at)
            entry = at+aux
            for _ in range(number):
                _, _, index, name, after = struct.unpack_from("<IHHII", data, entry)
                versions[index] = (text(rows[needs[6]][4]+file), text(rows[needs[6]][4]+name))
                entry += after
            at += following
    if defines := kind(0x6ffffffd):
        at = defines[4]
        for _ in range(defines[7]):
            _, _, index, _, _, aux, following = struct.unpack_from("<HHHHIII", data, at)
            versions[index] = ("", text(rows[defines[6]][4]+struct.unpack_from("<I", data, at+aux)[0]))
            at += following
    copies = {struct.unpack_from("<I", data, r[4]+24*i+12)[0] for r in rows if r[1] == 4 and r[2] & 2 for i in range(r[5]//24)
              if struct.unpack_from("<I", data, r[4]+24*i+8)[0] == 5}
    counts = kind(0x6fffffff)
    for i, (name, info, _, place, _, _) in enumerate(symbols(table), 1):
        number = struct.unpack_from("<H", data, counts[4]+2*i)[0] if counts else 1
        library, version = versions.get(number % 0x8000, ("", "")) if number % 0x8000 > 1 else ("", "")
        name = text(rows[table[6]][4]+name)
        if not place or i in copies:
            out.append(("asks", name, library, version))
        elif info//16:
            out.append(("export", name, version, number >> 15))
    return out


def providers(paths, wanted):
    """The first library with each of these names, for symbols without a version. A symbol that only its version finds does not count."""
    found = {}
    for path in paths:
        data = path.read_bytes()
        if data[:4] != b"\x7fELF" or data[16] != 3:
            continue
        rows = tables(data)
        own = next((row[1] for row in rows if row[0] == "soname"), path.name)
        for row in rows:
            if row[0] == "export" and row[1] in wanted and not row[3]:
                found.setdefault(row[1], (own, row[2]))
    return found


def report(bald, folder, args, selector=("--flavor", "ld.bfd")):
    """What Bald chooses for a command, as lines for the checker, or none if it refuses."""
    p = subprocess.run([bald, *selector, *args, "--trace", "--trace", "--print-gc-sections", "-Map=map", "-o", "bald"],
                       cwd=folder, text=True, capture_output=True)
    if p.returncode:
        return None
    removed = r"bald: removing unused section '(.*)' in file '(.*)'"
    out = [("file", f) for line in p.stdout.splitlines() if not re.fullmatch(removed, line) and (f := loaded(line, folder))]
    out += [("gone", file, name) for name, file in re.findall(removed, p.stdout+p.stderr)]
    text = (folder/"map").read_text()
    for row in slot_stage.parts(text).splitlines():
        file, name, at = row.split("\t")
        out.append(("part", file, name, int(at)))
    rows = [row for row in tables((folder/"bald").read_bytes()) if row[0] != "soname"]
    # The file does not say which library has a name without a version. The loader takes the first one that it needs.
    needed = [row[1] for row in rows if row[0] == "library"]
    open_ = {row[1] for row in rows if row[0] == "asks" and not row[2]}
    paths = [folder/line for line in p.stdout.splitlines() if not re.fullmatch(removed, line) and (folder/line).is_file()]
    known = {name: at for name, at in providers(paths, open_).items() if at[0] in needed and not at[1]}
    return out+[("asks", row[1], *known[row[1]]) if row[0] == "asks" and row[1] in known and not row[2] else row for row in rows]


def judge(job):
    bald, checker, (name, folder, args) = job
    rows = report(bald, folder, args)
    if rows is None:
        return name, args, "Bald refuses"
    (folder/"report").write_text("".join("\t".join(map(str, row))+"\n" for row in rows))
    p = subprocess.run([checker, "report", "--", *args], cwd=folder, text=True, capture_output=True)
    return name, args, "refused by the Lean linker: "+p.stderr.strip() if p.returncode == 2 else p.stdout.strip() or f"crashed: {p.stderr}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker", type=Path, help="the compiled SelectionStageMain")
    parser.add_argument("--bald", type=Path, required=True)
    parser.add_argument("--only", nargs="+", default=[""], help="start of the names of the cases to run")
    parser.add_argument("--random", type=int, default=300)
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--verbose", action="store_true")
    args = parser.parse_args()
    totals, bad = Counter(), 0
    with tempfile.TemporaryDirectory() as root, ThreadPoolExecutor(os.cpu_count()) as pool:
        jobs = [(args.bald.resolve(), args.checker.resolve(), c) for c in slot_stage.commands(Path(root), args.only, args.random, args.seed)]
        for name, command, result in pool.map(judge, jobs):
            word = result.split(":")[0].split(" ")[0]
            totals[word] += 1
            if match := re.match(r"fits: (\d+) names, (\d+) not shown, (\d+) changes", result):
                totals.update(names=int(match[1]), unseen=int(match[2]), changes=int(match[3]))
            wrong = word in ("differs", "missed", "crashed")
            bad += wrong
            if wrong or args.verbose:
                print(name, result, *(command if name.startswith("random") else []))
    print(dict(totals))
    require(totals["fits"] and not bad, f"{bad} choices do not fit")


if __name__ == "__main__":
    main()
