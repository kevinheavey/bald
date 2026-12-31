"""Datasets of recorded links: tar files with an index, of which a replay fetches only the parts that it needs.

Several corpora share one dataset on Hugging Face, each in a folder of its own. This writes such
a folder, uploads what is new of it, and fetches from it. Nothing outside the folder is ever written.
Used by the dataset.py of rust-corpus, vcpkg-corpus and brew-corpus, which know what the objects are."""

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
import urllib.error
import urllib.request
import zlib

DATASET = "kheavey/gentoo-linker-corpus"
HUB = "https://huggingface.co"
PACK_BYTES = 400 << 20
# Ranges in one pack that are this close are fetched together: Hugging Face limits the number of requests.
GAP, SPAN = 4 << 20, 64 << 20
COLUMNS = ("sha256", "kind", "pack", "offset", "stored_size", "size")
INDEX = "objects.csv.gz"
PACK = r"data/pack-\d{5}\.tar"


def sha256(path):
    with open(path, "rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


def fresh(path):
    """An empty directory. What a build made can be read-only."""
    if path.exists():
        for folder, _, _ in os.walk(path):
            os.chmod(folder, 0o700)
        shutil.rmtree(path)
    path.mkdir(parents=True)
    return path


def objects_in(text):
    return {row["sha256"]: row for row in csv.DictReader(io.StringIO(text))}


def table(rows):
    """Compressed JSON lines or, for tuples, a CSV file. The same rows give the same bytes."""
    rows, text = list(rows), io.StringIO()
    if rows and isinstance(rows[0], dict):
        text.writelines(json.dumps(row)+"\n" for row in rows)
    else:
        csv.writer(text, lineterminator="\n").writerows(rows)
    return gzip.compress(text.getvalue().encode(), 9, mtime=0)


def unpacked(folder, keep=False):
    """Unpack the `.zst` files of a directory to `plain` and return each one's true hash and size, by its name's hash."""
    paths = sorted(folder.glob("*.zst"))
    if not paths:
        return {}
    plain, names = fresh(folder/"plain"), folder/"names.txt"
    # Windows limits the length of a command.
    names.write_text("".join(f"{path}\n" for path in paths))
    subprocess.run(["zstd", "-dqf", "-T0", f"--output-dir-flat={plain}", "--filelist", names], check=True)
    found = {path.name: (sha256(path), path.stat().st_size) for path in plain.iterdir()}
    if not keep:
        fresh(plain).rmdir()
    return found


def filled(path, numbers):
    """A text of the dataset, with the value of `name` in the place of each `@name@`."""
    return re.sub(r"@(\w+)@", lambda found: str(numbers[found[1]]), path.read_text()).encode()


class Corpus:
    """One corpus's folder of the dataset, and the local store that its objects are fetched into.

    `pin` is the file with the dataset's revision, `tables` are the names of the index files, `work` is a scratch
    directory, and `where` gives an object's place in the store from its row of the index: a `.zst` file, or the file
    itself for the kind "archive"."""

    def __init__(self, folder, pin, tables, work, where):
        if not re.fullmatch(r"[a-z0-9]+", folder):
            raise ValueError(f"{folder!r} is not the name of a corpus's folder")
        self.folder, self.pin, self.tables, self.work, self.where = folder, pin, tables, work, where

    def source(self, place=None):
        return Source(self, place)

    def fetch(self, source, rows, records=None):
        """Download objects, check them, and put them into the store, or the texts of records into `records`."""
        rows = [row for row in rows if records is not None or not self.where(row).exists()]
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
            work = fresh(self.work/f"fetch.{os.getpid()}.{i}")
            for row in span["rows"]:
                at = int(row["offset"])-span["start"]
                (work/(row["sha256"]+("" if row["kind"] == "archive" else ".zst"))).write_bytes(data[at:at+int(row["stored_size"])])
            found = unpacked(work)
            for row in span["rows"]:
                sha = row["sha256"]
                path = work/(sha if row["kind"] == "archive" else f"{sha}.zst")
                if (sha256(path) if row["kind"] == "archive" else found.get(sha, ("",))[0]) != sha:
                    raise SystemExit(f"{sha} in {span['pack']} does not have its contents")
                if records is not None:
                    records[sha] = subprocess.run(["zstd", "-dcq", path], check=True, stdout=subprocess.PIPE).stdout
                else:
                    self.where(row).parent.mkdir(parents=True, exist_ok=True)
                    path.replace(self.where(row))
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

    def before(self, place):
        """The objects of the revision that `place` has or that is pinned, and the hashes of its packs."""
        if not (place/"SHA256SUMS").exists() and not self.pin.exists():
            return {}, {}
        source = self.source(place if (place/"SHA256SUMS").exists() else None)
        objects = objects_in(next(source.tables(INDEX)))
        lines = (line.split("  ", 1) for line in source.get("SHA256SUMS").decode().splitlines())
        return objects, {name: sha for sha, name in lines if name.startswith("data/")}

    def write(self, place, packs, sums, files):
        """Write the index of the finished `packs`, the other files, and SHA256SUMS with the hashes of the packs before."""
        files = {INDEX: table([COLUMNS, *(tuple(row[column] for column in COLUMNS) for row in packs.index)]), **files}
        for name, data in files.items():
            (place/name).write_bytes(data)
            sums[name] = hashlib.sha256(data).hexdigest()
        for name in packs.new:
            sums[name] = sha256(place/name)
        (place/"SHA256SUMS").write_text("".join(f"{sha}  {name}\n" for name, sha in sorted(sums.items())))

    def upload(self, place, dataset=DATASET, own=None):
        """Add a directory's files to the folder in the dataset. Needs a login (`hf auth login`). Pins the new revision.

        `own` is a pattern for the names of a dataset that has other files than packs and tables; it is not pinned."""
        pattern = own or "|".join([PACK, *map(re.escape, self.tables)])
        listed = dict(reversed(line.split("  ", 1)) for line in (place/"SHA256SUMS").read_text().splitlines())
        before = files_of(dataset)
        there = {path.removeprefix(f"{self.folder}/"): what for path, (what, _) in before.items() if path.startswith(f"{self.folder}/")}
        for path in place.rglob("*"):
            name = path.relative_to(place).as_posix()
            if path.is_symlink() or path.is_file() and not re.fullmatch(pattern+r"|README\.md|LICENSES\.md|SHA256SUMS", name):
                sys.exit(f"{path} does not belong to the dataset")
            if name.startswith(("data/", "sources/")) and there.get(name, listed.get(name)) not in (listed.get(name), path.stat().st_size) and path.is_file():
                sys.exit(f"{name} is in the dataset with other contents")
        if wrong := [name for name, sha in listed.items() if (place/name).exists() and sha256(place/name) != sha]:
            sys.exit(f"not what SHA256SUMS says: {', '.join(wrong[:5])}")
        if lost := [name for name in listed if name not in there and not (place/name).exists()]:
            sys.exit(f"neither here nor in the dataset: {', '.join(lost[:5])}")
        # This only adds files. Another upload at the same moment makes it fail, and what was sent need not be sent again.
        for attempt in range(5):
            if subprocess.run(["hf", "upload", dataset, place, self.folder, "--repo-type", "dataset", "--commit-message", f"Add to {self.folder}/"]).returncode == 0:
                break
            time.sleep(10*2**attempt)
        else:
            sys.exit("the upload failed")
        revision = json.loads(ask_hub(f"api/datasets/{dataset}")[0])["sha"]
        if ask_hub(f"datasets/{dataset}/resolve/{revision}/{self.folder}/SHA256SUMS")[0] != (place/"SHA256SUMS").read_bytes():
            sys.exit(f"{dataset} at {revision} does not have this SHA256SUMS")
        after = files_of(dataset, revision)
        if changed := [path for path, what in before.items() if not path.startswith(f"{self.folder}/") and after.get(path) != what]:
            print(f"warning: these files of others changed since the upload began: {', '.join(changed[:5])}")
        if not own:
            self.pin.write_text(json.dumps(dict(revision=revision, sums=sha256(place/"SHA256SUMS")), indent=1)+"\n")
        print(f"{dataset} is at {revision}")


class Source:
    """A corpus's folder of the dataset, in a directory or on Hugging Face at the pinned revision."""

    def __init__(self, corpus, place=None):
        self.pin = json.loads(corpus.pin.read_text()) if corpus.pin.exists() else None
        self.corpus = corpus
        if place:
            self.base, self.name = str(place), None
        elif self.pin:
            self.base = f"{HUB}/datasets/{DATASET}/resolve/{self.pin['revision']}/{corpus.folder}"
            self.name = self.pin["revision"][:12]
        else:
            sys.exit("no dataset is pinned yet: name a directory with --from")

    def get(self, path, start=None, length=None):
        if not self.base.startswith("https://"):
            with open(Path(self.base)/path, "rb") as file:
                file.seek(start or 0)
                return file.read(-1 if length is None else length)
        headers = {"User-Agent": f"{self.corpus.folder}-link-corpus"}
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
                time.sleep(pause(error, attempt))

    def tables(self, *names):
        """The checked contents of some of the dataset's files. Those of a pinned revision are kept."""
        kept = self.corpus.work/f"dataset-{self.name}" if self.name else None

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


class Facts:
    """What a linker's output has, compressed: nearly all of a record's text, of which publishing needs only the size and kind."""

    def __init__(self, facts):
        self.bytes, self.filetype = facts.get("bytes"), facts.get("filetype")
        self.text = zlib.compress(json.dumps(facts).encode(), 1)

    def read(self):
        return json.loads(zlib.decompress(self.text))


class Texts(dict):
    """The texts of records by hash, compressed in memory: those of a whole dataset are several gigabytes."""

    def __setitem__(self, sha, text):
        super().__setitem__(sha, zlib.compress(text, 1))

    def __getitem__(self, sha):
        return zlib.decompress(super().__getitem__(sha))

    def values(self):
        return (self[sha] for sha in self)


class Packs:
    """Writes objects that the dataset does not have yet to new tar files."""

    def __init__(self, corpus, place, known, level=19):
        """`level` is zstd's for records. Files are compressed already."""
        self.level = level
        self.place, self.rows, self.queue, self.waiting = place, known, {}, 0
        self.next = 1+max((int(re.search(r"\d+", row["pack"])[0]) for row in known.values()), default=-1)
        self.new, self.size = [], PACK_BYTES
        self.work = fresh(corpus.work/"publish")

    def add(self, sha, kind, path=None, text=None):
        """An object: a `file` with the path of its `.zst`, an `archive` that is stored as it is, or the text of a `record`."""
        if sha not in self.rows and sha not in self.queue:
            self.queue[sha] = (kind, path, text)
            self.waiting += len(text or b"")
            if len(self.queue) == 1000 or self.waiting > 1 << 28:
                self.flush()

    def flush(self):
        def pack(sha):
            kind, path, text = self.queue[sha]
            if kind == "record":
                subprocess.run(["zstd", "-q", f"-{self.level}", "-o", self.work/f"{sha}.zst"], input=text, check=True)
            elif kind == "file":
                (self.work/f"{sha}.zst").symlink_to(path)
        with ThreadPoolExecutor(os.cpu_count()) as pool:
            list(pool.map(pack, self.queue))
        found = unpacked(self.work)
        for sha, (kind, path, _) in self.queue.items():
            stored = path if kind == "archive" else self.work/f"{sha}.zst"
            true, size = (sha256(path), path.stat().st_size) if kind == "archive" else found[sha]
            if true != sha:
                sys.exit(f"{stored} does not have the contents that its name says")
            self.write(sha, kind, stored, size)
        self.queue, self.waiting = {}, 0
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

    def finish(self):
        """Write what is left, and make the index: a row for each object, those of the packs before too."""
        self.flush()
        self.close()
        self.work.rmdir()
        self.index = sorted(self.rows.values(), key=lambda row: (row["pack"], int(row["offset"])))
        return self.index


def pause(error, attempt):
    """The seconds to wait before another request."""
    # `RateLimit` says how many seconds are left until more requests are allowed.
    wait = re.search(r"\bt=(\d+)", (getattr(error, "headers", None) or {}).get("RateLimit") or "") if getattr(error, "code", None) == 429 else None
    return int(wait[1])+1 if wait else 2**attempt


def ask_hub(path):
    for attempt in range(7):
        try:
            with urllib.request.urlopen(urllib.request.Request(f"{HUB}/{path}", headers={"User-Agent": "link-corpus"}), timeout=120) as answer:
                return answer.read(), answer.headers.get("Link") or ""
        except OSError as error:
            if attempt == 6 or getattr(error, "code", None) in (401, 403, 404):
                raise
            time.sleep(pause(error, attempt))


def files_of(dataset, revision="main"):
    """For each file of the dataset its SHA-256, or its size if it is small, and Git's hash of it."""
    path, files = f"api/datasets/{dataset}/tree/{revision}?recursive=true", {}
    while path:
        data, more = ask_hub(path)
        files |= {row["path"]: (row.get("lfs", {}).get("oid", row["size"]), row["oid"]) for row in json.loads(data) if row["type"] == "file"}
        following = re.search(rf"<{HUB}/([^>]+)>; rel=\"next\"", more)
        path = following and following[1]
    return files
