"""The corpus as a dataset of tar files with an index, so that others can replay it without compiling anything."""

from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import io
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import time
import tomllib
import urllib.error
import urllib.parse
import urllib.request

import build
import store
from corpus_store import Corpus, Packs, filled, objects_in, table
from store import ROOT, archive, blob, crates, sha256, write_json

SOURCES = "kheavey/gentoo-linker-corpus-sources"
TABLES = ("objects.csv.gz", "units.jsonl.gz", "links.jsonl.gz", "licenses.csv.gz", "left-out.csv.gz")
# Licences that do not allow to pass a work on freely. What names one, or none at all, is left out.
NOT_FREE = re.compile(r"\b(BUSL|SSPL|Elastic|Commons-Clause|proprietary|UNLICENSED|NC-|-NC|-ND)", re.I)


def base_rows():
    return [line.split("\t") for line in store.BASE.read_text().splitlines() if not line.startswith("#")]


# Reading a dataset

def where(row):
    """The store's place for an object. A record is unpacked at once, so it has none."""
    return archive(row["sha256"]) if row["kind"] == "archive" else blob(row["sha256"])


CORPUS = Corpus("rust", store.HERE/"dataset.json", TABLES, ROOT/"work", where)


def contents(unit):
    """The stored files that a unit needs."""
    return {sha for link in unit["links"] for sha in link["files"].values()} | {sha for sha, _ in unit["extra"].values()}


def fetch(units, place=None, sources=False):
    """Get what tests of some units need. Objects that the store has are not fetched again. With `sources`, also what builds need."""
    source = CORPUS.source(place)
    objects, listed = source.tables("objects.csv.gz", "units.jsonl.gz")
    objects = objects_in(objects)
    listed = {(row["crate"], row["mode"]): row for row in map(json.loads, listed.splitlines())}
    pins, wanted, own = crates(), [], 0
    for name, mode in units:
        row = listed.get((name, mode))
        if not row or row["version"] != pins[name]["version"] or row["base"] != sha256(store.BASE)[:12]:
            print(f"{name} {mode}: not in the dataset")
        elif build.is_built(name, mode) and hashlib.sha256(gzip.decompress(build.unit_path(name, mode).read_bytes())).hexdigest() != row["record"]:
            own += 1
        else:
            wanted.append(row)
    if own:
        print(f"{own} units are kept as this store has them, which is not as in the dataset")
    records = {}
    CORPUS.fetch(source, [objects[sha] for sha in {sha for row in wanted for sha in (row["record"], *row["references"].values())}], records)
    needed = {sha for sha, _ in base_rows()} | {pins[row["crate"]]["sha256"] for row in wanted}
    for row in wanted:
        needed |= contents(json.loads(records[row["record"]]))
        if sources:
            needed |= {sha for _, _, sha in store.locked(row["crate"])}
    count, total = CORPUS.fetch(source, [objects[sha] for sha in needed])
    # A unit counts as built once it is there, so it comes after all that it needs.
    for row in wanted:
        for linker, sha in row["references"].items():
            path = ROOT/"refs"/linker/row["crate"]/f"{row['mode']}.json.gz"
            if not path.exists():
                write_json(path, json.loads(records[sha]))
        if not build.is_built(row["crate"], row["mode"]):
            write_json(build.unit_path(row["crate"], row["mode"]), json.loads(records[row["record"]]))
    print(f"{len(wanted)} units are ready; {count} objects were fetched, {total/1e9:.2f} GB")


# Writing a dataset

def crate_licence(sha, name, version):
    """What a crate's archive says of its licence: the expression, or the file that has the terms."""
    with tarfile.open(archive(sha), "r:gz") as file:
        package = tomllib.loads(file.extractfile(f"{name}-{version}/Cargo.toml").read().decode())["package"]
        said = package.get("license") or (f"see {package['license-file']}" if package.get("license-file") else "")
        if not said:
            texts = [member.name.split("/", 1)[1] for member in file if re.fullmatch(r"[^/]+/(LICEN[CS]E|COPYING)[^/]*", member.name, re.I)]
            said = f"see {', '.join(sorted(texts))}" if texts else ""
    return said, package.get("repository", "")


def package_facts(sha, url):
    """A Debian package's name, its source package with its version, and the licences that its copyright file names, or the package that has the file."""
    parts = {name.split(".tar")[0]: body for name, body in store.ar_members(archive(sha).read_bytes())}

    def unpacked(data):
        return tarfile.open(fileobj=io.BytesIO(subprocess.run(["zstd", "-dcq"], input=data, stdout=subprocess.PIPE, check=True).stdout))
    with unpacked(parts["control"]) as file:
        control = dict(re.findall(r"^([\w-]+): (.*)$", file.extractfile("./control").read().decode(), re.M))
    package, source = control["Package"], re.fullmatch(r"(\S+)(?: \((.*)\))?", control.get("Source", control["Package"]))
    folder, found = f"./usr/share/doc/{package}", None
    with unpacked(parts["data"]) as file:
        for member in file:
            if member.name.rstrip("/") in (folder, f"{folder}/copyright") and member.issym():
                found = member.linkname.removeprefix("../").removesuffix("/copyright")
            elif member.name == f"{folder}/copyright":
                text = file.extractfile(member).read().decode(errors="replace")
                found = {name.strip() for name in re.findall(r"^License: *(\S.*)$", text, re.M)} | set(re.findall(r"/usr/share/common-licenses/([\w.-]*\w)", text))
    return package, source[1], source[2] or control["Version"], found


def base_licences():
    """For each archive of the base system its licences, the file that states them, its source package and version."""
    debs = [(sha, url) for sha, url in base_rows() if url.endswith(".deb")]
    if others := [url for _, url in debs if not re.search(r"/pool/(main|universe)/", url)]:
        sys.exit(f"not from the free parts of Ubuntu: {', '.join(others)}")
    with ThreadPoolExecutor(4) as pool:
        facts = dict(zip((sha for sha, _ in debs), pool.map(lambda row: package_facts(*row), debs)))
    found, said = {package: names for package, _, _, names in facts.values()}, {}
    for sha, url in base_rows():
        if sha not in facts:
            said[sha] = ("MIT OR Apache-2.0", "the COPYRIGHT files in it", url, "")
            continue
        package, source, version, names = facts[sha]
        while isinstance(names, str):
            package, names = names, found[names]
        if names is None:
            sys.exit(f"{url} has no copyright file")
        said[sha] = (", ".join(sorted(names)), f"usr/share/doc/{package}/copyright in {package}", source, version)
    return said


def reference_paths(name, mode):
    return {path.parent.parent.name: path for path in sorted((ROOT/"refs").glob(f"*/{name}/{mode}.json.gz"))}


def publish(units, place):
    """Write the dataset with these units to a directory. Packs of the revision before stay as they are and need not be there."""
    old, sums = CORPUS.before(place)
    pins = crates()
    # Licences first: they decide what is left out.
    left_out = [("crate", "mode", "reason"), *((*unit, "not recorded yet") for unit in units if not build.is_built(*unit))]
    units = [unit for unit in units if build.is_built(*unit)]
    archives = {}
    for name in sorted({name for name, _ in units}):
        archives[pins[name]["sha256"]] = (name, pins[name]["version"])
        archives |= {sha: (package, version) for package, version, sha in store.locked(name)}
    archives = {sha: archives[sha] for sha in sorted(archives, key=archives.get)}
    with ThreadPoolExecutor(4) as pool:
        crate_said = dict(zip(archives, pool.map(lambda sha: crate_licence(sha, *archives[sha]), archives)))
    base_said = base_licences()
    refused = {sha: said or "none given" for sha, (said, _) in crate_said.items() if not said or NOT_FREE.search(said)}
    licences, kept = [("kind", "name", "version", "sha256", "license", "license_file", "source")], []
    for name, mode in units:
        needs = {pins[name]["sha256"]} | {sha for _, _, sha in store.locked(name)}
        if bad := sorted(needs & refused.keys(), key=archives.get):
            left_out.append((name, mode, "; ".join(f"licence of {' '.join(archives[sha])}: {refused[sha]}" for sha in bad)))
        else:
            kept.append((name, mode, needs))
    used = set().union(*(needs for _, _, needs in kept))
    packs = Packs(CORPUS, place, old)
    for sha, url in base_rows():
        packs.add(sha, "archive", archive(sha))
        said, file, origin, version = base_said[sha]
        licences.append(("base", url.rsplit("/", 1)[1], version, sha, said, file, origin))
    rows, links = [], []
    for name, mode, _ in kept:
        path = build.unit_path(name, mode)
        text = gzip.decompress(path.read_bytes())
        unit, record, references = json.loads(text), hashlib.sha256(text).hexdigest(), {}
        packs.add(pins[name]["sha256"], "archive", archive(pins[name]["sha256"]))
        packs.add(record, "record", text=text)
        kinds = {}
        for linker, path in reference_paths(name, mode).items():
            text = gzip.decompress(path.read_bytes())
            references[linker] = hashlib.sha256(text).hexdigest()
            kinds[linker] = json.loads(text)
            packs.add(references[linker], "record", text=text)
        for sha in dict.fromkeys(sha for link in unit["links"] for _, sha in sorted(link["files"].items())) | dict.fromkeys(sorted(sha for sha, _ in unit["extra"].values())):
            packs.add(sha, "file", blob(sha))
        rows.append(dict(crate=name, version=pins[name]["version"], mode=mode, license=crate_said[pins[name]["sha256"]][0], complete=unit["complete"],
                         links=len(unit["links"]), test_programs=len(unit["tests"]), states=len(unit["states"]), compile_seconds=unit["seconds"],
                         base=unit["base"], record=record, references=references))
        done = kinds.get("default", {}).get("links", {})
        for number, link in enumerate(unit["links"]):
            state = next((i for i, end in enumerate(unit["states"]) if number < end), 0)
            links.append(dict(crate=name, mode=mode, number=number, state=state, linker=link["name"], cwd=link["cwd"], output=link["out"], arguments=link["argv"],
                              inputs=len(link["files"]), exit_code=done.get(str(number), {}).get("code"), output_sha256=done.get(str(number), {}).get("sha"),
                              output_size=done.get(str(number), {}).get("size")))
    # The sources of the dependencies come last, since only builds need them.
    for sha in archives:
        if sha in used:
            packs.add(sha, "archive", archive(sha))
            licences.append(("crate", *archives[sha], sha, crate_said[sha][0], "", crate_said[sha][1]))
    index = packs.finish()
    said = Counter(row[4] for row in licences[1:] if row[0] == "crate")
    copyleft = sorted({(row[1], row[2], row[4]) for row in licences[1:] if row[0] == "crate" and re.search(r"GPL", row[4]) and not re.search(r"\bOR\b", row[4])})
    unnamed = [row for row in licences[1:] if row[0] == "base" and not row[4]]
    numbers = dict(crates=len({row["crate"] for row in rows}), units=len(rows), links=len(links), programs=sum(row["test_programs"] for row in rows),
                   hours=f"{sum(row['compile_seconds'] for row in rows)/3600:.0f}", objects=len(index),
                   stored=f"{sum(int(row['stored_size']) for row in index)/1e9:.1f}", plain=f"{sum(int(row['size']) for row in index)/1e9:.1f}",
                   left_out=len(left_out)-1, copyleft="\n".join(f"| {name} {version} | {licence} |" for name, version, licence in copyleft),
                   unnamed="\n".join(f"| {row[1]} | {row[5]} |" for row in unnamed), licences="\n".join(f"| {name} | {count} |" for name, count in said.most_common()))
    CORPUS.write(place, packs, sums, {
        "units.jsonl.gz": table(rows), "links.jsonl.gz": table(links), "licenses.csv.gz": table(licences), "left-out.csv.gz": table(left_out),
        **{name: filled(store.HERE/"dataset"/name, numbers) for name in ("README.md", "LICENSES.md")}})
    print(f"{len(rows)} units, {len(links)} links and {len(index)} objects, {numbers['stored']} GB; new packs: {len(packs.new)}; {len(left_out)-1} units are left out")


def publish_sources(place):
    """Write the source packages of the base system to a directory, for a dataset of their own."""
    rows, wanted, said = [("package", "source", "version", "files")], {}, base_licences()
    for sha, url in base_rows():
        if url.endswith(".deb"):
            _, _, source, version = said[sha]
            rows.append((url.rsplit("/", 1)[1], source, version, f"{source}_{version.partition(':')[2] or version}"))
            wanted.setdefault(rows[-1][3], set()).add(url.rsplit("/", 1)[0])

    def get(url, target):
        for attempt in range(5):
            try:
                with urllib.request.urlopen(urllib.request.Request(url, headers={"User-Agent": "rust-link-corpus"}), timeout=120) as answer, open(target, "wb") as file:
                    shutil.copyfileobj(answer, file)
                return
            except OSError as error:
                if attempt == 4 or getattr(error, "code", None) == 404:
                    raise
                time.sleep(2**attempt)

    def take(item):
        name, pools = item
        folder = place/"sources"/name
        if (folder/f"{name}.dsc").exists():
            return
        folder.mkdir(parents=True, exist_ok=True)
        # A source package can have binary packages in several pools, but is itself in only one.
        for pool in sorted(pools):
            try:
                get(f"{pool}/{urllib.parse.quote(name)}.dsc", folder/".dsc")
                break
            except urllib.error.HTTPError as error:
                if error.code != 404 or pool == max(pools):
                    raise
        for sha, file in re.findall(r"^ ([0-9a-f]{64}) \d+ (\S+)$", (folder/".dsc").read_text(), re.M):
            get(f"{pool}/{urllib.parse.quote(file)}", folder/file)
            if sha256(folder/file) != sha:
                sys.exit(f"{file} is not what {name}.dsc says")
        (folder/".dsc").rename(folder/f"{name}.dsc")
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(take, sorted(wanted.items())))
    (place/"packages.csv").write_bytes(gzip.decompress(table(rows)))
    (place/"README.md").write_text((store.HERE/"dataset"/"SOURCES.md").read_text())
    files = sorted(path for path in place.rglob("*") if path.is_file() and path.name != "SHA256SUMS" and ".cache" not in path.parts)
    (place/"SHA256SUMS").write_text("".join(f"{sha256(path)}  {path.relative_to(place)}\n" for path in files))
    print(f"{len(wanted)} source packages, {sum(path.stat().st_size for path in files)/1e9:.2f} GB")


def upload(place, sources):
    """Add a directory's files to the dataset, or those of `publish_sources` to its own."""
    CORPUS.upload(place, *((SOURCES, r"packages\.csv|sources/[^/]+/[^/]+") if sources else ()))
