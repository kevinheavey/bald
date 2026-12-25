"""The corpus as a dataset of tar files with an index, so that others can replay it without compiling anything."""

from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import csv
import gzip
import hashlib
import io
import json
import os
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
from store import ROOT, archive, blob, crates, fresh, read_json, sha256, write_json

PIN = store.HERE/"dataset.json"
# Other corpora share these datasets. All that this one has is in its folder, and nothing outside is ever written.
FOLDER, DATASET, SOURCES = "rust", "kheavey/gentoo-linker-corpus", "kheavey/gentoo-linker-corpus-sources"
HUB = "https://huggingface.co"
PACK_BYTES = 400 << 20
# Ranges in one pack that are this close are fetched together: Hugging Face limits the number of requests.
GAP, SPAN = 4 << 20, 64 << 20
TABLES = ("objects.csv.gz", "units.jsonl.gz", "links.jsonl.gz", "licenses.csv.gz", "left-out.csv.gz")
COLUMNS = ("sha256", "kind", "pack", "offset", "stored_size", "size")
# Licences that do not allow to pass a work on freely. What names one, or none at all, is left out.
NOT_FREE = re.compile(r"\b(BUSL|SSPL|Elastic|Commons-Clause|proprietary|UNLICENSED|NC-|-NC|-ND)", re.I)


def base_rows():
    return [line.split("\t") for line in store.BASE.read_text().splitlines() if not line.startswith("#")]


# Reading a dataset

class Source:
    """A dataset in a directory or on Hugging Face."""

    def __init__(self, place=None):
        self.pin = json.loads(PIN.read_text()) if PIN.exists() else None
        if place:
            self.base, self.name = str(place), None
        elif self.pin:
            self.base = f"{HUB}/datasets/{DATASET}/resolve/{self.pin['revision']}/{FOLDER}"
            self.name = self.pin["revision"][:12]
        else:
            sys.exit("no dataset is pinned yet: name a directory with --from")

    def get(self, path, start=None, length=None):
        if not self.base.startswith("https://"):
            with open(Path(self.base)/path, "rb") as file:
                file.seek(start or 0)
                return file.read(-1 if length is None else length)
        headers = {"User-Agent": "rust-link-corpus"}
        if start is not None:
            headers["Range"] = f"bytes={start}-{start+length-1}"
        for attempt in range(7):
            try:
                with urllib.request.urlopen(urllib.request.Request(f"{self.base}/{path}", headers=headers), timeout=120) as answer:
                    if start is not None and answer.status != 206:
                        raise OSError("the server sent all of the file")
                    data = answer.read()
                if length is None or len(data) == length:
                    return data
                raise OSError(f"{len(data)} bytes, not {length}")
            except OSError as error:
                if attempt == 6 or getattr(error, "code", None) in (401, 403, 404):
                    raise
                # `RateLimit` says how many seconds are left until more requests are allowed.
                wait = re.search(r"\bt=(\d+)", (getattr(error, "headers", None) or {}).get("RateLimit") or "") if getattr(error, "code", None) == 429 else None
                time.sleep(int(wait[1])+1 if wait else 2**attempt)

    def tables(self, *names):
        """The checked contents of some of the dataset's files. Those of a pinned revision are kept."""
        kept = ROOT/"work"/f"dataset-{self.name}" if self.name else None

        def read(name):
            if kept and (kept/name).exists():
                return (kept/name).read_bytes()
            data = self.get(name)
            if kept:
                kept.mkdir(parents=True, exist_ok=True)
                own = kept/f".{name}.{os.getpid()}"
                own.write_bytes(data)
                own.replace(kept/name)
            return data
        sums = read("SHA256SUMS")
        if self.name and hashlib.sha256(sums).hexdigest() != self.pin["sums"]:
            sys.exit("SHA256SUMS is not the pinned one")
        listed = dict(reversed(line.split("  ", 1)) for line in sums.decode().splitlines())
        for name in names:
            data = read(name)
            if hashlib.sha256(data).hexdigest() != listed[name]:
                sys.exit(f"{name} is not what SHA256SUMS says")
            yield gzip.decompress(data).decode()


def objects_in(text):
    return {row["sha256"]: row for row in csv.DictReader(io.StringIO(text))}


def verified(folder):
    """Unpack the `.zst` files of a directory and return each one's true hash and size, by its name's hash."""
    paths = sorted(folder.glob("*.zst"))
    if not paths:
        return {}
    plain = fresh(folder/"plain")
    subprocess.run(["zstd", "-dq", "-T0", f"--output-dir-flat={plain}", *paths], check=True)
    found = {path.name: (sha256(path), path.stat().st_size) for path in plain.iterdir()}
    fresh(plain).rmdir()
    return found


def where(row):
    """The store's place for an object. A record is unpacked at once, so it has none."""
    return archive(row["sha256"]) if row["kind"] == "archive" else blob(row["sha256"])


def fetch_objects(source, rows, records=None):
    """Download objects, check them, and put them into the store, or the texts of records into `records`."""
    rows = [row for row in rows if records is not None or not where(row).exists()]
    spans = []
    for row in sorted(rows, key=lambda row: (row["pack"], int(row["offset"]))):
        start, end = int(row["offset"]), int(row["offset"])+int(row["stored_size"])
        last = spans[-1] if spans else None
        if last and last["pack"] == row["pack"] and start-last["end"] <= GAP and end-last["start"] <= SPAN:
            last["end"] = end
            last["rows"].append(row)
        else:
            spans.append(dict(pack=row["pack"], start=start, end=end, rows=[row]))
    total, done = sum(int(row["stored_size"]) for row in rows), 0

    def take(numbered):
        i, span = numbered
        data = source.get(span["pack"], span["start"], span["end"]-span["start"])
        work = fresh(ROOT/"work"/f"fetch.{os.getpid()}.{i}")
        for row in span["rows"]:
            at = int(row["offset"])-span["start"]
            (work/(row["sha256"]+("" if row["kind"] == "archive" else ".zst"))).write_bytes(data[at:at+int(row["stored_size"])])
        found = verified(work)
        for row in span["rows"]:
            sha = row["sha256"]
            path = work/(sha if row["kind"] == "archive" else f"{sha}.zst")
            if (sha256(path) if row["kind"] == "archive" else found.get(sha, ("",))[0]) != sha:
                raise SystemExit(f"{sha} in {span['pack']} does not have its contents")
            if records is not None:
                records[sha] = subprocess.run(["zstd", "-dcq", path], check=True, stdout=subprocess.PIPE).stdout
            else:
                where(row).parent.mkdir(parents=True, exist_ok=True)
                path.replace(where(row))
        fresh(work).rmdir()
        return sum(int(row["stored_size"]) for row in span["rows"])
    shown = time.time()
    with ThreadPoolExecutor(6) as pool:
        for size in pool.map(take, enumerate(spans)):
            done += size
            if time.time()-shown > 10:
                shown = time.time()
                print(f"    {done/1e9:.2f} of {total/1e9:.2f} GB", flush=True)
    return len(rows), total


def contents(unit):
    """The stored files that a unit needs."""
    return {sha for link in unit["links"] for sha in link["files"].values()} | {sha for sha, _ in unit["extra"].values()}


def fetch(units, place=None, sources=False):
    """Get what tests of some units need. Objects that the store has are not fetched again. With `sources`, also what builds need."""
    source = Source(place)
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
    fetch_objects(source, [objects[sha] for sha in {sha for row in wanted for sha in (row["record"], *row["references"].values())}], records)
    needed = {sha for sha, _ in base_rows()} | {pins[row["crate"]]["sha256"] for row in wanted}
    for row in wanted:
        needed |= contents(json.loads(records[row["record"]]))
        if sources:
            needed |= {sha for _, _, sha in store.locked(row["crate"])}
    count, total = fetch_objects(source, [objects[sha] for sha in needed])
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


def table(rows):
    """Compressed JSON lines or, for tuples, a CSV file. The same rows give the same bytes."""
    rows, text = list(rows), io.StringIO()
    if rows and isinstance(rows[0], dict):
        text.writelines(json.dumps(row)+"\n" for row in rows)
    else:
        csv.writer(text, lineterminator="\n").writerows(rows)
    return gzip.compress(text.getvalue().encode(), 9, mtime=0)


class Packs:
    """Writes objects that the dataset does not have yet to new tar files."""

    def __init__(self, place, known):
        self.place, self.rows, self.queue = place, known, {}
        self.next = 1+max((int(re.search(r"\d+", row["pack"])[0]) for row in known.values()), default=-1)
        self.new, self.size = [], PACK_BYTES
        self.work = fresh(ROOT/"work"/"publish")

    def add(self, sha, kind, path=None, text=None):
        if sha not in self.rows and sha not in self.queue:
            self.queue[sha] = (kind, path, text)
            if len(self.queue) == 1000:
                self.flush()

    def flush(self):
        for sha, (kind, path, text) in self.queue.items():
            if kind == "record":
                subprocess.run(["zstd", "-q", "-19", "-o", self.work/f"{sha}.zst"], input=text, check=True)
            elif kind == "file":
                (self.work/f"{sha}.zst").symlink_to(path)
        found = {}
        zst = sorted(self.work.glob("*.zst"))
        if zst:
            plain = fresh(self.work/"plain")
            subprocess.run(["zstd", "-dqf", "-T0", f"--output-dir-flat={plain}", *zst], check=True)
            found = {path.name: (sha256(path), path.stat().st_size) for path in plain.iterdir()}
        for sha, (kind, path, _) in self.queue.items():
            stored = path if kind == "archive" else self.work/f"{sha}.zst"
            true, size = (sha256(path), path.stat().st_size) if kind == "archive" else found[sha]
            if true != sha:
                sys.exit(f"{stored} does not have the contents that its name says")
            self.write(sha, kind, stored, size)
        self.queue = {}
        fresh(self.work)

    def write(self, sha, kind, path, size):
        length = path.stat().st_size
        if self.size+length > PACK_BYTES and self.size:
            self.name = f"data/pack-{self.next:05}.tar"
            self.next, self.size = self.next+1, 0
            self.close()
            self.new.append(self.name)
            (self.place/"data").mkdir(parents=True, exist_ok=True)
            self.file = open(self.place/self.name, "wb")
        member = tarfile.TarInfo(path.name if kind != "archive" else sha)
        member.size, member.mode = length, 0o644
        self.file.write(member.tobuf(tarfile.USTAR_FORMAT))
        self.rows[sha] = dict(sha256=sha, kind=kind, pack=self.name, offset=self.file.tell(), stored_size=length, size=size)
        with open(path, "rb") as source:
            shutil.copyfileobj(source, self.file)
        self.file.write(b"\0"*(-length % 512))
        self.size += length

    def close(self):
        if self.new:
            self.file.write(b"\0"*1024)
            self.file.close()


def publish(units, place):
    """Write the dataset with these units to a directory. Packs of the revision before stay as they are and need not be there."""
    old, sums = {}, {}
    if (place/"SHA256SUMS").exists() or PIN.exists():
        source = Source(place if (place/"SHA256SUMS").exists() else None)
        old = objects_in(next(source.tables("objects.csv.gz")))
        sums = {name: sha for sha, name in (line.split("  ", 1) for line in source.get("SHA256SUMS").decode().splitlines()) if name.startswith("data/")}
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
    packs = Packs(place, old)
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
    packs.flush()
    packs.close()
    index = sorted(packs.rows.values(), key=lambda row: (row["pack"], int(row["offset"])))
    files = {"objects.csv.gz": table([COLUMNS, *(tuple(row[column] for column in COLUMNS) for row in index)]), "units.jsonl.gz": table(rows),
             "links.jsonl.gz": table(links), "licenses.csv.gz": table(licences), "left-out.csv.gz": table(left_out)}
    said = Counter(row[4] for row in licences[1:] if row[0] == "crate")
    copyleft = sorted({(row[1], row[2], row[4]) for row in licences[1:] if row[0] == "crate" and re.search(r"GPL", row[4]) and not re.search(r"\bOR\b", row[4])})
    unnamed = [row for row in licences[1:] if row[0] == "base" and not row[4]]
    numbers = dict(crates=len({row["crate"] for row in rows}), units=len(rows), links=len(links), programs=sum(row["test_programs"] for row in rows),
                   hours=f"{sum(row['compile_seconds'] for row in rows)/3600:.0f}", objects=len(index),
                   stored=f"{sum(int(row['stored_size']) for row in index)/1e9:.1f}", plain=f"{sum(int(row['size']) for row in index)/1e9:.1f}",
                   left_out=len(left_out)-1, copyleft="\n".join(f"| {name} {version} | {licence} |" for name, version, licence in copyleft),
                   unnamed="\n".join(f"| {row[1]} | {row[5]} |" for row in unnamed), licences="\n".join(f"| {name} | {count} |" for name, count in said.most_common()))
    for name in ("README.md", "LICENSES.md"):
        text = (store.HERE/"dataset"/name).read_text()
        files[name] = re.sub(r"@(\w+)@", lambda found: str(numbers[found[1]]), text).encode()
    for name, data in files.items():
        (place/name).write_bytes(data)
        sums[name] = hashlib.sha256(data).hexdigest()
    for name in packs.new:
        sums[name] = sha256(place/name)
    (place/"SHA256SUMS").write_text("".join(f"{sha}  {name}\n" for name, sha in sorted(sums.items())))
    fresh(packs.work).rmdir()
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


def ask_hub(path):
    with urllib.request.urlopen(urllib.request.Request(f"{HUB}/{path}", headers={"User-Agent": "rust-link-corpus"}), timeout=120) as answer:
        return answer.read(), answer.headers.get("Link") or ""


def uploaded(dataset):
    """The hash of each large file, and the size of any other, that the dataset has in the folder."""
    path, files = f"api/datasets/{dataset}/tree/main/{FOLDER}?recursive=true", {}
    while path:
        try:
            data, more = ask_hub(path)
        except urllib.error.HTTPError as error:
            if error.code == 404:
                return {}
            raise
        files |= {row["path"].removeprefix(f"{FOLDER}/"): row.get("lfs", {}).get("oid", row["size"]) for row in json.loads(data) if row["type"] == "file"}
        following = re.search(rf"<{HUB}/([^>]+)>; rel=\"next\"", more)
        path = following and following[1]
    return files


def upload(place, sources):
    """Add a directory's files to the folder in the dataset. Needs a login (`hf auth login`). Pins the new revision of the corpus."""
    dataset, own = (SOURCES, r"packages\.csv|sources/[^/]+/[^/]+") if sources else (DATASET, r"data/pack-\d{5}\.tar|"+"|".join(map(re.escape, TABLES)))
    listed = dict(reversed(line.split("  ", 1)) for line in (place/"SHA256SUMS").read_text().splitlines())
    there = uploaded(dataset)
    for path in place.rglob("*"):
        name = str(path.relative_to(place))
        if path.is_symlink() or path.is_file() and not re.fullmatch(own+r"|README\.md|LICENSES\.md|SHA256SUMS", name):
            sys.exit(f"{path} does not belong to the dataset")
        if name.startswith(("data/", "sources/")) and there.get(name, listed.get(name)) not in (listed.get(name), path.stat().st_size) and path.is_file():
            sys.exit(f"{name} is in the dataset with other contents")
    if lost := [name for name in listed if name not in there and not (place/name).exists()]:
        sys.exit(f"neither here nor in the dataset: {', '.join(lost[:5])}")
    # This only adds files. Another upload at the same moment makes it fail, and what was sent need not be sent again.
    for attempt in range(5):
        if subprocess.run(["hf", "upload", dataset, place, FOLDER, "--repo-type", "dataset", "--commit-message", f"Add to {FOLDER}/"]).returncode == 0:
            break
        time.sleep(10*2**attempt)
    else:
        sys.exit("the upload failed")
    revision = json.loads(ask_hub(f"api/datasets/{dataset}")[0])["sha"]
    if ask_hub(f"datasets/{dataset}/resolve/{revision}/{FOLDER}/SHA256SUMS")[0] != (place/"SHA256SUMS").read_bytes():
        sys.exit(f"{dataset} at {revision} does not have this SHA256SUMS")
    if not sources:
        PIN.write_text(json.dumps(dict(revision=revision, sums=sha256(place/"SHA256SUMS")), indent=1)+"\n")
    print(f"{dataset} is at {revision}")
