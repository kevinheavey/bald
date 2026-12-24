"""Check what each linker makes of real commands against `Meaning.Means`.

GNU ld, LLD and Bald link every program from the exact arguments of a compiler driver. The files must
mean what the command says, and so must our own link. Then copies with one damaged part must not.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

import system_link
import system_link_languages
from link_reference_tools import driver_arguments, require

MODES = {"dynamic": ["-no-pie"], "pie": ["-pie"], "static": ["-static"], "static-pie": ["-static-pie"], "shared": ["-shared"]}
REFUSED = "all refuse"
FREE = "static int work(int n) { return n+4; }\nvoid _start(void) { __asm__ volatile(\"syscall\" :: \"a\"(60), \"D\"(work(3))); __builtin_unreachable(); }\n"


def cases():
    """A name, sources, flags for the compiler and flags for the link."""
    for mode, link in MODES.items():
        pic = ["-fPIC"] if mode == "shared" else []
        yield f"sort-{mode}", {"main.c": system_link.SORT, "work.c": system_link.WORK}, pic, [*link, "-lm", "-pthread"]
        yield f"start-{mode}", {"start.c": system_link.START}, ["-O1", *pic], link
        yield f"cxx-{mode}", {"stream.cc": system_link_languages.SOURCES["stream.cc"]}, ["-O1", *pic], [*link, "-pthread"]
        yield f"gc-{mode}", {"main.c": system_link.SORT, "work.c": system_link.WORK}, ["-O2", "-ffunction-sections", "-fdata-sections", *pic], \
            [*link, "-Wl,--gc-sections", "-lm", "-pthread"]
        yield f"free-{mode}", {"free.c": FREE}, pic, [*link, "-nostdlib"]
    yield "provider", {"provider.c": system_link.PROVIDER}, ["-fPIC"], ["-shared", "-Wl,-soname,libprovider.so"]


def damages(data):
    """Copies of a file with one part changed, by the name of the part."""
    u = struct.unpack_from
    out = {}

    def change(name, form, at, new):
        bad = bytearray(data)
        struct.pack_into(form, bad, at, new)
        out[name] = bytes(bad)

    entry, phoff = u("<QQ", data, 24)
    heads = [(phoff+56*i, *u("<IIQQQQQQ", data, phoff+56*i)) for i in range(u("<H", data, 56)[0])]
    loads = [h for h in heads if h[1] == 1]

    def near(a):
        return next(a-h[4]+h[3] for h in loads if h[4] <= a < h[4]+h[6])

    if entry:
        change("entry point", "<Q", 24, entry+1)
        change("instruction", "B", near(entry), data[near(entry)] ^ 1)
    code = next(h for h in loads if h[2] & 1)
    change("writable code", "<I", code[0]+4, code[2] | 2)
    for h in heads:
        if h[1] == 0x6474e552:
            change("RELRO", "<I", h[0], 0)
        if h[1] == 0x6474e550:
            # The place of the record for the function at the entry point.
            for at in range(h[3]+12, h[3]+h[6], 8):
                if h[4]+u("<i", data, at)[0] == entry:
                    change("unwind table", "<I", at+4, u("<I", data, at+4)[0]+4)
        if h[1] == 3:
            change("interpreter", "B", h[3]+1, data[h[3]+1] ^ 1)
        if h[1] == 7 and h[7] > 8:
            change("thread-local size", "<Q", h[0]+40, h[7]-8)
    tags = {}
    for h in heads:
        if h[1] == 2:
            for at in range(h[3], h[3]+h[6], 16):
                tags.setdefault(u("<Q", data, at)[0], (at, u("<Q", data, at+8)[0]))
    if 1 in tags:
        change("needed library", "<Q", tags[1][0], 21)
    if 7 in tags:
        first, size = near(tags[7][1]), tags[8][1]
        rows = [(at, *u("<QIIq", data, at)) for at in range(first, first+size, 24)]
        for kind, name in {8: "relative relocation", 6: "GOT relocation", 1: "word relocation", 5: "copy relocation"}.items():
            row = next((r for r in rows if r[2] == kind), None)
            if row and kind not in (5, 6):
                change(name, "<q", row[0]+16, row[4]+1)
            if row:
                change(name+" place", "<Q", row[0], row[1]+8)
    # Without libraries, GNU ld can leave slots that nothing uses.
    if 23 in tags and 1 in tags:
        at = near(tags[23][1])
        change("jump slot", "<I", at+12, u("<I", data, at+12)[0]+1)
    if 25 in tags and tags[27][1]:
        change("constructor count", "<Q", tags[27][0]+8, tags[27][1]-8)
    if 6 in tags and 0x6ffffef5 in tags:
        table, at = near(tags[6][1]), near(tags[0x6ffffef5][1])
        buckets, first, bloom, _ = u("<IIII", data, at)
        chain = at+16+8*bloom+4*buckets
        # The table can start with names that are not defined.
        last = max(u(f"<{buckets}I", data, at+16+8*bloom))
        own = next((i for i in range(first, last+1) if u("<H", data, table+24*i+6)[0] and u("<Q", data, table+24*i+16)[0]), None)
        if own:
            change("hash table", "<I", chain+4*(own-first), u("<I", data, chain+4*(own-first))[0] ^ 2)
            row = table+24*own
            change("exported value", "<Q", row+8, u("<Q", data, row+8)[0]+1)
            change("exported name", "<I", row, u("<I", data, row)[0]+1)
        if 0x6ffffff0 in tags:
            versions = near(tags[0x6ffffff0][1])
            for i in range(1, first):
                if u("<H", data, versions+2*i)[0] > 1:
                    change("version", "<H", versions+2*i, 1)
                    break
    return out


def link(job):
    root, linkers, checker, compiler, (name, sources, flags, extra) = job
    folder = root/f"{Path(compiler).name}-{name}"
    folder.mkdir()
    driver = {"gcc": "g++", "clang": "clang++"}[compiler] if any(s.endswith(".cc") for s in sources) else compiler
    objects = []
    for source, text in sources.items():
        (folder/source).write_text(text)
        subprocess.run([driver, "-w", *flags, "-c", source], cwd=folder, check=True)
        objects.append(str(folder/source.rsplit(".", 1)[0])+".o")
    args = driver_arguments(driver, *objects, *extra, "-o", "out")
    at = args.index("-o")
    del args[at:at+2]
    out = []
    for lld in (False, True):
        files = []
        for label, command in linkers.items():
            if label.startswith("lld") != lld:
                continue
            p = subprocess.run([*command, *args, "-o", folder/label], cwd=folder, text=True, capture_output=True)
            if p.returncode:
                out.append((name, compiler, label, "refused by the linker: "+p.stderr.strip().splitlines()[0][:150]))
            else:
                files.append(folder/label)
        broken = {}
        for f in files:
            for part, data in damages(f.read_bytes()).items():
                path = folder/f"damaged {part} {f.name}"
                path.write_bytes(data)
                broken[path.name] = path
        flavor = ["--flavor=ld.lld"] if lld else []
        p = subprocess.run([checker, *files, *broken.values(), "own", "--", *flavor, *args], cwd=folder, text=True, capture_output=True)
        rows = p.stdout.splitlines()
        if not files and not any(row.startswith("means") for row in rows):
            out = [row for row in out if (row[2].startswith("lld")) != lld]
            out.append((name, compiler, "lld" if lld else "gnu", REFUSED))
            continue
        if len(rows) != len(files)+len(broken)+1:
            out.append((name, compiler, "checker", (p.stderr or p.stdout).strip()[:300]))
        for row in rows:
            verdict, rest = row.split(" ", 1)
            if "/damaged " in rest:
                if verdict == "means":
                    out.append((name, compiler, "checker", "accepts "+rest.split("/damaged ")[-1]))
                continue
            label = Path(rest.split(":")[0]).name+("-lld" if lld and rest.startswith("own") else "")
            out.append((name, compiler, label, "" if verdict == "means" else f"{verdict}: {rest.split(': ', 1)[-1]}"))
    return out


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("checker", type=Path, help="the compiled SystemLinkMeaningMain")
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--only", nargs="+", default=[""], help="start of the names of the cases to run")
    args = parser.parse_args()
    checker = args.checker.resolve()
    linkers = {"gnu": [shutil.which("ld.bfd")], "lld": [shutil.which("ld.lld")]}
    if args.bald:
        bald = str(args.bald.resolve())
        linkers |= {"bald": [bald, "--flavor", "ld.bfd"], "lld-bald": [bald, "--flavor", "ld.lld"]}
    bad = 0
    with tempfile.TemporaryDirectory() as root:
        jobs = [(Path(root), linkers, checker, cc, case) for case in cases() for cc in ("gcc", "clang") if case[0].startswith(tuple(args.only))]
        with ThreadPoolExecutor(os.cpu_count()) as pool:
            for rows in pool.map(link, jobs):
                for name, compiler, label, problem in rows:
                    print(f"{name:18} {compiler:6} {label:9} {problem or 'means'}", flush=True)
                    bad += bool(problem) and problem != REFUSED
    require(not bad, f"{bad} problems")


if __name__ == "__main__":
    main()
