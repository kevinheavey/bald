"""Look through all of a dataset before it is published: whole files, nothing of Microsoft's, no licence that forbids it."""

from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
import gzip
import json
import os
from pathlib import Path
import sys
import tarfile

import dataset
import licences
from corpus_store import INDEX, fresh, objects_in, sha256, unpacked


def one_pack(job):
    place, name, rows, theirs, parts = job
    work = fresh(dataset.ROOT/"work"/f"check.{os.getpid()}")
    with tarfile.open(place/name) as tar:
        tar.extractall(work, filter="data")
    if {path.stem for path in work.glob("*.zst")} != set(rows):
        return [(name, "does not have the files that the index says")], {}
    found = unpacked(work, keep=True)
    wrong = [(sha, "does not have its contents") for sha, (true, _) in found.items() if true != sha]
    plain, ports = work/"plain", defaultdict(set)
    for sha, kind in rows.items():
        if kind == "file":
            wrong += [(sha, what) for what in dataset.look(plain/sha, theirs, parts)]
            for port in licences.built_from((plain/sha).read_bytes()):
                ports[port].add(sha)
    fresh(work).rmdir()
    return wrong, ports


def check(place):
    """Exits with an error if anything is found that may not be published.

    There is no search for secrets or personal data: GitHub's machines make everything from public sources, and have none."""
    _, theirs, parts = dataset.microsoft()
    index = objects_in(gzip.decompress((place/INDEX).read_bytes()).decode())
    listed = dict(reversed(line.split("  ", 1)) for line in (place/"SHA256SUMS").read_text().splitlines())
    here = {path.relative_to(place).as_posix(): path for path in place.rglob("*") if path.is_file() and path.name != "SHA256SUMS"}
    wrong = [(name, "is not listed in SHA256SUMS" if name not in listed else "is not what SHA256SUMS says")
             for name, path in here.items() if listed.get(name) != sha256(path)]
    packs = defaultdict(dict)
    for sha, row in index.items():
        packs[row["pack"]][sha] = row["kind"]
    jobs = [(place, name, packs[name], theirs, parts) for name in here if name.startswith("data/")]
    made_of = defaultdict(set)
    with ProcessPoolExecutor(max(1, os.cpu_count()//2)) as pool:
        for bad, ports in pool.map(one_pack, jobs):
            wrong += bad
            for port, names in ports.items():
                made_of[port] |= names
    described = {row["port"] for row in dataset.json_lines(gzip.decompress((place/"licenses.jsonl.gz").read_bytes()).decode())}
    # A static library can bring another port into a link.
    for port, names in sorted(made_of.items()):
        if not licences.licence_is_free(licences.about(dataset.vcpkg_tree(), port)["license"]):
            wrong.append((min(names), f"was built from {port}, whose licence is not free ({len(names)} files)"))
        if port not in described:
            wrong.append((min(names), f"was built from {port}, of which licenses.jsonl.gz has no text"))
    print(f"{len(jobs)} packs with {sum(len(job[2]) for job in jobs)} objects")
    for name, what in wrong:
        print(f"  {name}: {what}")
    if wrong:
        sys.exit(f"{len(wrong)} problems: nothing may be published")
    print("every file is whole, and nothing of Microsoft's was found")
