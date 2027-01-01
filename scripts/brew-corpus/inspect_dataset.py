"""Look through all of a dataset before it is published: nothing of Apple's, no secrets, no personal data."""

from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
import gzip
import hashlib
import json
import os
import re
import subprocess
import sys
import tarfile

import dataset
import licences
import machine
from corpus_scan import KNOWN, domains, endings, no_address, scan, works
from corpus_store import INDEX, fresh, objects_in, sha256, unpacked

ARCHIVE_LIMIT = 16 << 30
# Between two string literals of C that the compiler joins, also in a macro of several lines.
JOINT = re.compile(rb'"(?:\s|\\\r?\n|//[^\n]*\n)*"')
# Exact texts that no source has as text, each looked at with the bytes around it.
REVIEWED = {
    ("address", b"tools@fidoalliance.org"): "in the FIDO Alliance's public test certificates, which libfido2's source has as numbers",
    ("address", b"F@U.TH"): "random bytes of a table",
    ("address", b"0@v.me"): "numbers of a table in libcerf's tests",
    ("environment", b'USERNAME="jeremy"'): "a made-up user in Tor's tests, whose source has it with escaped quotes",
    ("address", b"drectve@comp.id"): "the end of .drectve and then @comp.id, names in the COFF files that LLVM's code writes",
    ("address", b"admin@Manageds-Virtual-Machine.local"): "the account and the name of every guest, which a program notes as where it was compiled",
    ("address", b"brew@Tahoe-arm64.local"): "the machine on which Homebrew built its Open MPI, whose library says so",
    ("address", b"Jl4z@c.gm"): "bytes of a Korean character table of Perl's Encode",
    ("address", b"r@i.fmy"): "bytes amid others by chance in debug information of embree",
    ("address", b"7@karen8.jpg"): "an image of leptonica's tests, after another byte",
    ("address", b"o@fish24.jpg"): "an image of leptonica's tests, after another byte",
    ("token", b"sk-Kamtsjatski-simmertiid"): "the end of a time zone's name in ICU's West Frisian data",
    ("token", b"sk-Kamtsjatski-standerttiid"): "the end of a time zone's name in ICU's West Frisian data",
}


def one_pack(job):
    place, name, rows, files, members = job
    work = fresh(dataset.ROOT/"work"/f"check.{os.getpid()}")
    with tarfile.open(place/name) as tar:
        tar.extractall(work, filter="data")
    if {path.stem for path in work.glob("*.zst")} != set(rows):
        return [(name, "does not have the files that the index says")], set(), {}, set(), set()
    wrong, formulae, programs, hosts = [], defaultdict(set), set(), set()
    for sha, (true, _) in unpacked(work, keep=True).items():
        data = (work/"plain"/sha).read_bytes()
        if true != sha:
            wrong.append((sha, "does not have its contents"))
        if rows[sha] != "file":
            hosts |= set().union(*map(machine.hosts, json.loads(data)["links"]))
            continue
        kind = machine.kind_of(data)
        if kind == "program":
            programs.add(sha)
        if not kind:
            wrong.append((sha, "is neither an object, a library, bitcode, a program nor text"))
        # A member that Apple's libraries have too can be an empty object. Those hold nothing of anybody's.
        if sha in files or (hashlib.sha256(data.rstrip(b"\0")).hexdigest() in members and len(data) > 1024):
            wrong.append((sha, "is a file of Apple's"))
        if data[:8] == b"!<arch>\n" and any(len(member) > 1024 and hashlib.sha256(member.rstrip(b"\0")).hexdigest() in members for member in machine.members(data)):
            wrong.append((sha, "has a member of a library of Apple's"))
        for formula in set(dataset.BUILT_FROM.findall(data)):
            formulae[formula.decode()].add(sha)
    hits = scan(work/"plain")
    fresh(work).rmdir()
    return wrong, hits, formulae, programs, hosts


def in_source(job):
    """Which of some byte strings stand in a file of a source archive."""
    path, needles = job
    left, total = set(needles), 0
    overlap, found = max(map(len, left), default=0), set()
    for _, file in licences.members(path):
        tail = b""
        while left and (data := file.read(1 << 20)):
            total += len(data)
            data = tail+data
            seen = {needle for needle in left if needle in data}
            # A long text can be in several string literals, one after the other.
            if any(len(needle) > 24 and needle[:12] in data for needle in left-seen):
                joined = JOINT.sub(b"", data)
                seen |= {needle for needle in left if needle in joined}
            found |= seen
            left -= seen
            tail = data[-overlap:]
        if not left:
            break
        if total > ARCHIVE_LIMIT:
            raise ValueError(f"{path} unpacks to too much")
    return found


def shown(place, index, wanted):
    """For each flagged text, by its file's hash, the formulae with links that use the file, and the bytes around the text."""
    def data(row):
        with open(place/row["pack"], "rb") as pack:
            pack.seek(int(row["offset"]))
            return subprocess.run(["zstd", "-dcq"], input=pack.read(int(row["stored_size"])), stdout=subprocess.PIPE, check=True).stdout
    users = defaultdict(set)
    for row in index.values():
        if row["kind"] == "record" and (place/row["pack"]).exists():
            text = data(row)
            for sha in {sha for sha, _ in wanted if sha.encode() in text}:
                users[sha].add(json.loads(text)["formula"])
    for sha, text in wanted:
        if sha in index:
            found = data(index[sha])
            at = max(found.find(text), found.find(text.decode("latin-1").encode("utf-16-le")))
            yield f"{sha[:12]} of {', '.join(sorted(users[sha])) or 'no link'}: {found[max(0, at-60):at+len(text)+60]!r}"


def check(place):
    """Exits with an error if anything is found that is not known to be public."""
    apple, members = dataset.apple_digests()
    index = objects_in(gzip.decompress((place/INDEX).read_bytes()).decode())
    listed = dict(reversed(line.split("  ", 1)) for line in (place/"SHA256SUMS").read_text().splitlines())
    here = {path.relative_to(place).as_posix(): path for path in place.rglob("*") if path.is_file() and path.name != "SHA256SUMS"}
    wrong = [(name, "is not listed in SHA256SUMS" if name not in listed else "is not what SHA256SUMS says")
             for name, path in here.items() if listed.get(name) != sha256(path)]
    works(dataset.ROOT/"work")
    packs = defaultdict(dict)
    for sha, row in index.items():
        packs[row["pack"]][sha] = row["kind"]
    jobs = [(place, name, packs[name], apple, members) for name in here if name.startswith("data/")]
    hits, made_of, programs, hosts = set(), defaultdict(set), set(), set()
    with ProcessPoolExecutor(max(1, os.cpu_count()//2)) as pool:
        for bad, seen, formulae, some, needed in pool.map(one_pack, jobs):
            wrong += bad
            hits |= seen
            programs |= some
            hosts |= needed
            for formula, names in formulae.items():
                made_of[formula] |= names
    wrong += [(sha, "is a program that no plugin needs") for sha in sorted(programs-hosts)]
    texts = list(dataset.json_lines(gzip.decompress((place/"licenses.jsonl.gz").read_bytes()).decode()))
    for row in texts:
        if not licences.licence_is_free(row["license"]) or not (row["text"] or "").strip():
            wrong.append((row["formula"], "has no free licence or no licence text"))
    # A library that another formula built has the other's code, and its licence.
    for formula, names in sorted(made_of.items()):
        if formula not in {row["formula"] for row in texts}:
            wrong.append((min(names), f"was built from {formula}, of which licenses.jsonl.gz has no text ({len(names)} files)"))
    work = fresh(dataset.ROOT/"work"/"tables")
    for name, path in here.items():
        if not name.startswith("data/"):
            (work/name).write_bytes(gzip.decompress(path.read_bytes()) if name.endswith(".gz") else path.read_bytes())
    # The licence texts are in the public sources. They have the addresses of authors.
    hits |= {hit for hit in scan(work) if hit[2] not in ("licenses.jsonl.gz",)}
    fresh(work).rmdir()
    files = defaultdict(set)
    for what, text, name in hits:
        if not KNOWN.fullmatch(text):
            files[what, text].add(name)
    # What stands in a formula's public sources is no secret, wherever a compiler or an include put it.
    known, left = domains(), set(files)
    sources = {}
    infos = {row["sha256"]: dict(name=row["formula"], source=dict(url=row["source"], checksum=row["sha256"])) for row in texts}
    problems = dict(zip(infos, dataset.fetch_sources(infos.values(), attempts=2)))
    for row in texts:
        info = infos[row["sha256"]]
        if problem := problems[row["sha256"]]:
            print(f"  not searched, so that more texts may be reported: {row['formula']}: {problem}")
        else:
            sources[row["sha256"]] = dataset.source_path(info)
    for shorter in (False, True):
        needles = {key: endings(*key) if shorter else [key[1]] for key in left}
        wanted = sorted({text for found in needles.values() for text in found})
        found = set()
        with ProcessPoolExecutor() as pool:
            for there in pool.map(in_source, [(path, wanted) for path in sources.values() if wanted]):
                found |= there
        left = {key for key in left if found.isdisjoint(needles[key])}
    noise = {(what, text) for what, text in left if what == "address" and no_address(text, known)}
    left -= noise
    reviewed = left & set(REVIEWED)
    left -= reviewed
    print("".join(f"  around it: {line}\n" for line in shown(place, index, [(min(files[key]), key[1]) for key in sorted(left)])), end="")
    for what, text in sorted(left):
        names = sorted(files[what, text])
        wrong.append((names[0], f"{what}: {text.decode('latin-1')!r}, which no source has ({len(names)} files)"))
    print(f"{len(jobs)} packs with {sum(len(job[2]) for job in jobs)} objects: {len(files)} texts, of which {len(files)-len(noise)-len(reviewed)-len(left)} are in the sources "
          f"of the {len(texts)} formulae {len(noise)} cannot be an address and {len(reviewed)} were reviewed")
    for _, text in sorted(noise):
        print(f"  no address: {text.decode('latin-1')!r}")
    for key in sorted(reviewed):
        print(f"  reviewed: {key[1].decode('latin-1')!r}, {REVIEWED[key]}")
    for name, what in wrong:
        print(f"  {name}: {what}")
    if wrong:
        sys.exit(f"{len(wrong)} problems: nothing may be published")
    print("nothing private and nothing of Apple's was found")
