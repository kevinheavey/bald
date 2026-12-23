#!/usr/bin/env python3
"""Check PDBs with bald-validate-pdb, and that it refuses damaged and outdated ones.

PeLinkMeaningReplay checks the program first and says where each input section
is. LLD and Bald link the programs of pe_link_meaning.py with debug information.
"""

from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from pe_link_meaning import arm64_windows, ERRORS, LINKERS, MACHINES, REPLAY, Image, Project, run

ROOT = Path(__file__).resolve().parent.parent


def build():
    subprocess.run(["cargo", "build", "--quiet", "--locked", "-p", "bald-validate-pdb"], cwd=ROOT, check=True)
    metadata = subprocess.check_output(["cargo", "metadata", "--locked", "--no-deps", "--format-version=1"], cwd=ROOT)
    return Path(json.loads(metadata)["target_directory"], "debug", "bald-validate-pdb")


def pages(raw):
    """The file position of each stream's first page. The last streams of these PDBs are small."""
    get = lambda at: struct.unpack_from("<I", raw, at)[0]
    block = get(32)
    assert get(44) <= block
    directory = get(get(52) * block) * block
    count = get(directory)
    at = directory + 4 + count * 4
    out = []
    for i in range(count):
        size = get(directory + 4 + i * 4)
        out.append(get(at) * block if size not in (0, 0xFFFFFFFF) else None)
        at += 0 if size == 0xFFFFFFFF else 4 * ((size + block - 1) // block)
    return out


def damages(raw):
    """A field, what the checker has to say if it is wrong, and maybe a wrong value."""
    get = lambda at, size=4: int.from_bytes(raw[at:at + size], "little")
    streams = pages(raw)
    info, dbi = streams[1], streams[3]
    first = dbi + 64 + get(dbi + 24)
    section_map = first + get(dbi + 28)
    debug = section_map + sum(get(dbi + i) for i in (32, 36, 40, 52))
    assert debug + 12 <= dbi + 4096
    headers = streams[get(debug + 10, 2)]
    live = next(p for p in range(first + 4, section_map, 28) if get(p + 8) and get(p + 20))
    # The linker's own module has the last one of these numbers.
    linker = max(get(p + 16, 2) for p in range(first + 4, section_map, 28))
    assert get(live + 16, 2) != linker < 256
    yield info + 12, "PDB GUID or age"
    yield info + 8, "PDB GUID or age"
    yield dbi + 8, "DBI header or age"
    yield dbi + 58, "DBI header or age"
    yield dbi + 128, "PDB module"
    yield live + 4, "DBI contribution|PDB contribution"
    yield live + 8, "DBI contribution|PDB contribution"
    yield live + 16, "PDB contribution"
    yield live + 16, "missing PDB contribution", linker
    yield live + 20, "PDB contribution"
    yield section_map + 4 + 16, "DBI section map"
    yield headers + 12, "PDB section headers"


def check(tool, root, machine, linker, incremental):
    name = f"{machine}-{linker}{'-relinked' if incremental else ''}"
    project = Project(root / name, machine, LINKERS[linker], incremental, ("/debug", "/pdb:app.pdb"))
    work = project.work

    def verify(image="app.exe", pdb="app.pdb"):
        return subprocess.run([tool, image, pdb, "places"], cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)

    def refuse(what, reason, **kwargs):
        result = verify(**kwargs)
        if result.returncode != 1 or "panicked" in result.stdout or not any(r in result.stdout for r in reason.split("|")):
            ERRORS.append(f"{name}: {what} should fail with {reason}: {result.stdout}")

    count, previous = 0, None
    for stage in [(19, 7, "first", "one"), (19, 7, "second", "one"), (23, 9, "second", "one"), (23, 9, "second", "one")]:
        project.edit(*stage)
        project.link()
        run(REPLAY, "--places", "places", "app.exe", "lld-link", *project.exe, where=work)
        result = verify()
        if result.returncode:
            ERRORS.append(f"{name}: rejected {stage}: {result.stdout}")
            break
        raw = (work / "app.pdb").read_bytes()
        # A program that names another file, so that Bald's own stays as it is.
        image = (work / "app.exe").read_bytes()
        assert image.count(b"app.pdb\0") == 1
        (work / "bad.exe").write_bytes(image.replace(b"app.pdb\0", b"bad.pdb\0"))
        if previous is None:
            for at, reason, *new in damages(raw):
                (work / "bad.pdb").write_bytes(raw[:at] + bytes(new or [raw[at] ^ 1]) + raw[at + 1:])
                refuse(f"changed byte {at}", reason, image="bad.exe", pdb="bad.pdb")
                count += 1
            (work / "bad.pdb").write_bytes(raw[:-1])
            refuse("a truncated file", "MSF extent", image="bad.exe", pdb="bad.pdb")
            refuse("a PDB of another name", "CodeView PDB path", image="app.exe", pdb="bad.pdb")
            count += 2
        elif raw != previous:
            # The PDB from before the edit with the identity of the new one.
            old = bytearray(previous)
            for i, start, size in ((1, 8, 20), (3, 8, 4)):
                a, b = pages(old)[i] + start, pages(raw)[i] + start
                old[a:a + size] = raw[b:b + size]
            (work / "bad.pdb").write_bytes(old)
            refuse("an outdated PDB", "PDB contribution|DBI section map|PDB section headers|DBI contribution", image="bad.exe", pdb="bad.pdb")
            count += 1
        previous = raw
    if incremental and not project.patches:
        ERRORS.append(f"{name}: no link was a patch")
    return f"{result.stdout.strip()} ({name}, {count} other files rejected, {project.patches} patches)"


def main():
    os.environ["PATH"] += f"{os.pathsep}{arm64_windows.llvm_mingw()}"
    tool = build()
    with tempfile.TemporaryDirectory(prefix="pe-link-pdb-") as temporary, ThreadPoolExecutor() as pool:
        root = Path(os.environ.get("KEEP") or temporary)
        jobs = [pool.submit(check, tool, root, m, linker, i) for m in MACHINES
                for linker, i in (("lld", False), ("bald", False), ("bald", True))]
        for job in jobs:
            print(job.result(), flush=True)
    if ERRORS:
        sys.exit("\n".join(ERRORS))


if __name__ == "__main__":
    main()
