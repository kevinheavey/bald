"""Look through all of a dataset before it is published: nothing of Microsoft's, no secrets, no personal data."""

from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
import gzip
import hashlib
import json
import os
from pathlib import Path
import sys
import tarfile

import dataset
import licences
from corpus_scan import KNOWN, domains, endings, no_address, scan, works
from corpus_store import INDEX, fresh, objects_in, sha256, unpacked

def members(data):
    """The name and contents of each member of an archive but its indexes."""
    at = 8
    while at+60 <= len(data):
        name, size = data[at:at+16].rstrip(), int(data[at+48:at+58])
        if name not in (b"/", b"//", b"/<ECSYMBOLS>/", b"/<XFGHASHMAP>/"):
            yield name, data[at+60:at+60+size]
        at += 60+size+size % 2


def only_names(member):
    """Whether an archive's member is one of those that a linker makes for each DLL: names and tables, without code."""
    if member[:4] == b"\0\0\xff\xff" and member[4:6] == b"\0\0":
        return True
    count, end = int.from_bytes(member[2:4], "little"), 20+int.from_bytes(member[16:18], "little")
    return bool(count) and all(member[at:at+8].rstrip(b"\0") in (b".debug$S", b".idata$2", b".idata$3", b".idata$4", b".idata$5", b".idata$6")
                               for at in range(end, end+40*count, 40))


def look(path, theirs, parts):
    """What is wrong with a file by itself."""
    if not dataset.kind_of(path):
        return ["is neither an object, a library, a resource, a type database nor text"]
    data = path.read_bytes()
    wrong = ["is a file of Microsoft's"] if path.name in theirs or path.name in parts and not only_names(data) else []
    if data.startswith(b"!<arch>\n"):
        wrong += [f"has Microsoft's {name.decode('latin-1')}" for name, member in members(data)
                  if not only_names(member) and hashlib.sha256(member).hexdigest() in parts]
    return wrong


def one_pack(job):
    place, name, rows, theirs, parts = job
    work = fresh(dataset.ROOT/"work"/f"check.{os.getpid()}")
    with tarfile.open(place/name) as tar:
        tar.extractall(work, filter="data")
    if {path.stem for path in work.glob("*.zst")} != set(rows):
        return [(name, "does not have the files that the index says")], set(), {}
    found = unpacked(work, keep=True)
    wrong = [(sha, "does not have its contents") for sha, (true, _) in found.items() if true != sha]
    plain, ports = work/"plain", defaultdict(set)
    for sha, kind in rows.items():
        if kind == "file":
            wrong += [(sha, what) for what in look(plain/sha, theirs, parts)]
            for port in licences.built_from((plain/sha).read_bytes()):
                ports[port].add(sha)
    hits = scan(plain)
    fresh(work).rmdir()
    return wrong, hits, ports


def in_sources(job):
    port, needles = job
    found, missing = licences.text_in_sources(dataset.vcpkg_tree(), port, dataset.ROOT/"sources", needles)
    return found, [f"{port}: {url}" for url in missing]


def check(place):
    """Exits with an error if anything is found that is not known to be public."""
    _, theirs, parts = dataset.microsoft()
    index = objects_in(gzip.decompress((place/INDEX).read_bytes()).decode())
    listed = dict(reversed(line.split("  ", 1)) for line in (place/"SHA256SUMS").read_text().splitlines())
    here = {path.relative_to(place).as_posix(): path for path in place.rglob("*") if path.is_file() and path.name != "SHA256SUMS"}
    wrong = [(name, "is not listed in SHA256SUMS" if name not in listed else "is not what SHA256SUMS says")
             for name, path in here.items() if listed.get(name) != sha256(path)]
    works(dataset.ROOT/"work")
    packs = defaultdict(dict)
    for sha, row in index.items():
        packs[row["pack"]][sha] = row["kind"]
    jobs = [(place, name, packs[name], theirs, parts) for name in here if name.startswith("data/")]
    hits, made_of = set(), defaultdict(set)
    with ProcessPoolExecutor(max(1, os.cpu_count()//2)) as pool:
        for bad, seen, ports in pool.map(one_pack, jobs):
            wrong += bad
            for port, names in ports.items():
                made_of[port] |= names
            hits |= seen
    described = {row["port"] for row in dataset.json_lines(gzip.decompress((place/"licenses.jsonl.gz").read_bytes()).decode())}
    # A static library can bring another port into a link.
    for port, names in sorted(made_of.items()):
        if not licences.licence_is_free(licences.about(dataset.vcpkg_tree(), port)["license"]):
            wrong.append((min(names), f"was built from {port}, whose licence is not free ({len(names)} files)"))
        if port not in described:
            wrong.append((min(names), f"was built from {port}, of which licenses.jsonl.gz has no text"))
    # The texts and tables, too.
    work = fresh(dataset.ROOT/"work"/"tables")
    for name, path in here.items():
        if not name.startswith("data/"):
            (work/name).write_bytes(gzip.decompress(path.read_bytes()) if name.endswith(".gz") else path.read_bytes())
    hits |= scan(work)
    ports = sorted({row["port"] for row in dataset.json_lines((work/"units.jsonl.gz").read_text())})
    fresh(work).rmdir()
    files = defaultdict(set)
    for what, text, name in hits:
        if not KNOWN.fullmatch(text):
            files[what, text].add(name)
    known_domains = domains()
    # What stands in a port's public sources is no secret, wherever a compiler or an include put it.
    left, unread = set(files), []
    for shorter in (False, True):
        needles = {key: endings(*key) if shorter else [key[1]] for key in left}
        found = set()
        with ProcessPoolExecutor() as pool:
            wanted = sorted({text for texts in needles.values() for text in texts})
            for there, missing in pool.map(in_sources, [(port, wanted) for port in ports if wanted]):
                found |= there
                unread += missing
        left = {key for key in left if found.isdisjoint(needles[key])}
    noise = {(what, text) for what, text in left if what == "address" and no_address(text, known_domains)}
    left -= noise
    for what, text in sorted(left):
        names = sorted(files[what, text])
        wrong.append((names[0], f"{what}: {text.decode('latin-1')!r}, which no source has ({len(names)} files)"))
    print(f"{len(jobs)} packs with {sum(len(job[2]) for job in jobs)} objects: {len(files)} texts, of which {len(files)-len(noise)-len(left)} are in the sources "
          f"of the {len(ports)} ports and {len(noise)} cannot be an address")
    for _, text in sorted(noise):
        print(f"  no address: {text.decode('latin-1')!r}")
    for url in sorted(set(unread)):
        print(f"  could not be read: {url}")
    for name, what in wrong:
        print(f"  {name}: {what}")
    if wrong:
        sys.exit(f"{len(wrong)} problems: nothing may be published")
    print("nothing private and nothing of Microsoft's was found")
