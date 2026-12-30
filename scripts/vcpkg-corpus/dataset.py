#!/usr/bin/env python3
"""The recorded links of vcpkg ports as a dataset: collect them, publish them and fetch them again. See README.md."""

import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
import csv
import gzip
import hashlib
import io
from itertools import chain
import json
import os
from functools import lru_cache
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import time
import urllib.request
import zlib

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent)]
import licences
from corpus_store import Corpus, Packs, Texts, filled, fresh, objects_in, sha256, table

ROOT = Path(os.environ.get("VCPKG_CORPUS", Path.home()/"vcpkg-corpus")).resolve()
REPOSITORY = "kevinheavey/bald"
TABLES = ("objects.csv.gz", "units.jsonl.gz", "links.jsonl.gz", "licenses.jsonl.gz", "microsoft.csv.gz", "left-out.csv.gz")
# What a file can be. An image, a program say, is never an input of a link that is kept.
KINDS = {b"!<arch>\n": "library", b"\x64\x86": "object", b"\x4c\x01": "object", b"\x64\xaa": "object", b"Microsoft C/C++ MSF 7.00": "types"}
MACHINES = {"x64": b"\x64\x86", "x86": b"\x4c\x01", "arm64": b"\x64\xaa"}


def blob(sha):
    return ROOT/"cas"/sha[:2]/f"{sha}.zst"


CORPUS = Corpus("vcpkg", HERE/"dataset.json", TABLES, ROOT/"work", lambda row: blob(row["sha256"]))


def unit_path(triplet, port):
    return ROOT/"units"/triplet/f"{port}.json.gz"


def read_unit(triplet, port):
    return json.loads(gzip.decompress(unit_path(triplet, port).read_bytes()))


# Collecting what the workflow recorded

def collect(runs, triplets=()):
    """Download the captures and results that GitHub still has, of some runs or of all, to `captures/RUN/NAME`."""
    wanted, page = [], 1
    while page:
        found = json.loads(subprocess.run(["gh", "api", f"repos/{REPOSITORY}/actions/artifacts?per_page=100&page={page}"], check=True, stdout=subprocess.PIPE).stdout)
        for row in found["artifacts"]:
            place = ROOT/"captures"/str(row["workflow_run"]["id"])/row["name"]
            if (not row["expired"] and re.match("vcpkg-corpus-(links|results)-", row["name"]) and not place.exists()
                    and (not runs or row["workflow_run"]["id"] in runs)
                    and (not triplets or "-probe-system" in row["name"] or "-".join(row["name"].split("-")[3:5]) in triplets)):
                wanted.append((row["id"], place, row["size_in_bytes"]))
        page = page+1 if len(found["artifacts"]) == 100 else None
    print(f"{len(wanted)} artifacts to download, {sum(size for *_, size in wanted)/1e9:.2f} GB", flush=True)

    def take(row):
        number, place, _ = row
        own = fresh(place.with_name(f".{place.name}"))
        for attempt in range(5):
            with open(own/"zip", "wb") as file:
                if not subprocess.run(["gh", "api", f"repos/{REPOSITORY}/actions/artifacts/{number}/zip"], stdout=file).returncode:
                    break
            time.sleep(2**attempt)
        subprocess.run([sys.executable, "-I", "-m", "zipfile", "-e", own/"zip", own/"files"], check=True)
        (own/"files").rename(place)
        fresh(own).rmdir()
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(take, wanted))


class Facts:
    """What a linker's output has, compressed: nearly all of a record's text, of which publishing needs only the size."""

    def __init__(self, facts):
        self.bytes, self.text = facts.get("bytes"), zlib.compress(json.dumps(facts).encode(), 1)

    def read(self):
        return json.loads(zlib.decompress(self.text))


def packed(link):
    """A link's record with its facts compressed. `text_of` writes them out again."""
    return {key: Facts(value) if key in ("link", "lld") and isinstance(value, dict) else value for key, value in link.items()}


def captured():
    """For each triplet and port the links of the newest capture that has most of them whole, and how many were compiler tests."""
    found, tests = defaultdict(lambda: defaultdict(list)), Counter()
    for path in sorted((ROOT/"captures").glob("*/vcpkg-corpus-links-*/*/*.json")):
        # Ports that a job builds because another needs them are recorded under the other's name.
        place = path.parent.parent
        link = packed(json.loads(path.read_text(encoding="utf-8")))
        port, triplet = re.search(r"\\buildtrees\\([^\\]+)\\", link["output"])[1], "-".join(place.name.split("-")[3:5])
        if re.search(r"\\CompilerId\w*\\", link["output"]):
            tests[triplet, port] += 1
        else:
            found[triplet, port][int(place.parent.name), place].append((path.stem, link))
    # A job whose script failed does not say which tools it had, so nothing can be compared with its links.
    nameless = {place for runs in found.values() for _, place in runs if not tools_of(place)}
    for place in sorted(nameless):
        print(f"{place} is not used: it has no results that name its tools")
    found = {unit: usable for unit, runs in found.items() if (usable := {key: links for key, links in runs.items() if key[1] not in nameless})}
    best = {}
    for unit, runs in found.items():
        run, place = max(runs, key=lambda key: (sum(link["complete"] for _, link in runs[key]), key[0], key[1].name))
        best[unit] = run, place, runs[run, place]
    return best, {unit: count for unit, count in tests.items() if unit not in found}


@lru_cache(None)
def tools_of(place):
    """The tools that a capture was made with, from the results of the same job, or None."""
    for path in place.with_name(place.name.replace("-links-", "-results-")).glob("*.json"):
        if key := json.loads(path.read_text(encoding="utf-8")).get("key"):
            return {name: key[name] for name in ("vcpkg", "toolset", "sdk", "lld")}
    return None


def machine_of(triplet):
    """The machine that builds a triplet. The two have the same versions of Microsoft's libraries, but some files differ."""
    return "arm64" if triplet.startswith("arm64") else "x64"


def microsoft():
    """From `probe:system`: the files of Visual Studio's and the SDK's library directories on each machine, and all digests of them and of their members."""
    lists = sorted((ROOT/"captures").glob("*/vcpkg-corpus-results-*/probe-system/system.json.gz"), key=lambda path: int(path.parts[-4]))
    found, files, members = {"x64": {}, "arm64": {}}, set(), set()
    for path in lists:
        listed = json.loads(gzip.decompress(path.read_bytes()))
        machine = machine_of(path.parts[-3].removeprefix("vcpkg-corpus-results-"))
        found[machine] |= {name.lower(): {**row, "path": name, "toolset": listed["toolset"], "sdk": listed["sdk"]} for name, row in listed["files"].items()}
        files |= {row["sha256"] for row in listed["files"].values()}
        members |= {sha for row in listed["files"].values() for sha in row.get("members", ())}
    if missing := [machine for machine, listed in found.items() if not listed]:
        raise SystemExit(f"no result of probe:system for {', '.join(missing)} is there: run it in the workflow, then `collect`")
    return found, files, members


def plain(path):
    """A Windows path as `microsoft` has it: a build writes the same one in several ways."""
    return re.sub(r"\\+", r"\\", path.lower().replace("/", "\\"))


def facts_again(triplet, port):
    """The newest facts of a unit's links that `replay.py --reference` made from the same inputs, by the link's number."""
    paths = sorted((ROOT/"captures").glob(f"*/vcpkg-corpus-results-*/facts/{triplet}/{port}.json.gz"), key=lambda path: int(path.relative_to(ROOT).parts[1]))
    return json.loads(gzip.decompress(paths[-1].read_bytes())) if paths else {}


# Publishing

def vcpkg_tree():
    """The pinned vcpkg, for its ports' versions, licences and sources."""
    from run import VCPKG, VCPKG_SHA256
    place = ROOT/f"vcpkg-{VCPKG}"
    if not place.exists():
        ROOT.mkdir(parents=True, exist_ok=True)
        archive = ROOT/"vcpkg.tar.gz"
        urllib.request.urlretrieve(f"https://github.com/microsoft/vcpkg/archive/{VCPKG}.tar.gz", archive)
        if sha256(archive) != VCPKG_SHA256:
            raise SystemExit("vcpkg's archive has another digest")
        with tarfile.open(archive) as tar:
            tar.extractall(ROOT, filter="data")
    return place


def copyrights(tree, ports):
    """The version, licence, sources and copyright text of each port. A text belongs to the objects that are made of the port."""
    found = {}
    for port in ports:
        about = licences.about(tree, port)
        about["problems"] += licences.fetch_sources(about["sources"], ROOT/"sources").values()
        text, problems = licences.copyright_text(tree, port, ROOT/"sources")
        problems = about["problems"]+problems
        if not text:
            raise SystemExit(f"{port} has no copyright text: {problems}")
        found[port] = {**about, "copyright": text}
    return found


def without_text(tree, port):
    """Why no copyright text of a port can be published, if there is none. A failed download is an error if it may work the next time."""
    failed = licences.fetch_sources(licences.about(tree, port)["sources"], ROOT/"sources")
    text, problems = licences.copyright_text(tree, port, ROOT/"sources")
    if (text or "").strip():
        return None
    if not all(map(licences.lasting, failed.values())):
        raise SystemExit(f"{port} has no copyright text: {[*failed.values(), *problems]}")
    if failed:
        return f"its source cannot be downloaded ({'; '.join(failed.values())})"
    return f"the portfile's copyright text cannot be read ({'; '.join(dict.fromkeys(problems))})"


def store_files(wanted):
    """Compress captured files into the store: `wanted` has the path for each hash."""
    todo = defaultdict(list)
    for sha, path in wanted.items():
        if not blob(sha).exists():
            todo[sha[:2]].append(path)

    def take(item):
        part, paths = item
        own = fresh(ROOT/"work"/f"store.{part}")
        (own/"names.txt").write_text("".join(f"{path}\n" for path in paths))
        subprocess.run(["zstd", "-q", "-12", "-T1", f"--output-dir-flat={own}", "--filelist", own/"names.txt"], check=True)
        (ROOT/"cas"/part).mkdir(parents=True, exist_ok=True)
        for path in paths:
            (own/f"{path.name}.zst").replace(blob(path.name))
        fresh(own).rmdir()
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        list(pool.map(take, todo.items()))


def kind_of(path):
    """What a captured file is, by its contents, or None for what does not belong there."""
    with open(path, "rb") as file:
        head = file.read(32)
    if head[:2] == b"MZ":
        return None
    if head[:4] == b"\0\0\xff\xff":
        return "object"
    if head[:8] == b"\0\0\0\0\x20\0\0\0":
        return "resources"
    return next((kind for start, kind in KINDS.items() if head.startswith(start)), "text" if b"\0" not in head else None)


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
    if not kind_of(path):
        return ["is neither an object, a library, a resource, a type database nor text"]
    data = path.read_bytes()
    wrong = ["is a file of Microsoft's"] if path.name in theirs or path.name in parts and not only_names(data) else []
    if data.startswith(b"!<arch>\n"):
        wrong += [f"has Microsoft's {name.decode('latin-1')}" for name, member in members(data)
                  if not only_names(member) and hashlib.sha256(member).hexdigest() in parts]
    return wrong


def open_port(tree, port, capture, texts=False):
    """What `licences.about` says of a port, and why its files must stay out, if they must. With `texts` they need a copyright text, too."""
    about = licences.about(tree, port)
    if not licences.licence_is_free(about["license"]):
        return about, about["license"] or "none named"
    if "reviewed" in about:
        text = capture/"copyright"/port
        if not text.exists() or not licences.reviewed(port, about["version"], text.read_bytes()):
            return about, "none named, and the installed copyright file is not the one in licences.toml"
    return about, without_text(tree, port) if texts else None


def chosen(tree, triplets=(), texts=False):
    """The units that may be published, by triplet and port, the captured file for each hash, and rows for what is left out."""
    (machines, theirs, parts), (best, tests) = microsoft(), captured()
    left_out, kept, wanted = [("triplet", "port", "links", "reason")], {}, {}
    port_in = lru_cache(None)(lambda port, capture: open_port(tree, port, capture, texts))
    ports_of = lru_cache(None)(lambda path: licences.built_from(path.read_bytes()))
    wrong_in = lru_cache(None)(lambda path: look(path, theirs, parts))
    for (triplet, port), count in sorted(tests.items()):
        left_out.append((triplet, port, count, "links nothing but CMake's test of the compiler"))
    # The capture itself leaves out ports that must stay out, so only their results tell of them.
    built = {("-".join(path.parent.name.split("-")[3:5]), re.sub(r"\[.*", "", path.stem)) for path in (ROOT/"captures").glob("*/vcpkg-corpus-results-*/*.json")}
    for triplet, port in sorted(built-set(best)):
        if (tree/"ports"/port/"vcpkg.json").exists() and not licences.licence_is_free(name := licences.about(tree, port)["license"]):
            left_out.append((triplet, port, 0, f"licence: {name or 'none named'}"))
    for (triplet, port), (run, capture, links) in sorted(best.items()):
        if triplets and triplet not in triplets:
            continue
        about, closed = port_in(port, capture)
        if closed:
            left_out.append((triplet, port, len(links), f"licence: {closed}"))
            continue
        statics = set()
        whole, again, system = [], facts_again(triplet, port), machines[machine_of(triplet)]
        for number, link in links:
            # The resource that LLD made of a manifest is not an input.
            files = {name: sha for name, sha in link["files"].items() if not re.match(r"[a-z]:\\w\\log-link\\", name, re.I)}
            paths = {name: capture/"files"/sha[:2]/sha for name, sha in files.items()}
            # A static library brings another port's objects. Captures since 88714474b2 do not have those that must stay out.
            others = {other for name, path in paths.items() if name.lower().endswith(".lib") for other in ports_of(path)}-{port}
            shut = {name for names in link.get("withheld", {}).values() for name in names} | {other for other in others if port_in(other, capture)[1]}
            if shut:
                reason = f"licence of another port's library: {', '.join(sorted(shut))}"
            elif not link["complete"]:
                reason = "inputs not recorded whole: LLD failed, and link.exe did not list them"
            elif strange := [name for name, path in paths.items() if not kind_of(path)]:
                reason = f"not a link's input: {', '.join(strange)}"
            elif own := [name for name, sha in files.items() if sha in theirs]:
                reason = f"Microsoft's: {', '.join(own)}"
            elif own := [f"{name} {wrong_in(path)[0]}" for name, path in paths.items() if wrong_in(path)]:
                reason = f"not only the port's: {', '.join(own)}"
            elif unknown := [name for name in link["system"] if plain(name) not in system]:
                reason = f"needs files that probe:system does not list: {', '.join(unknown)}"
            else:
                wanted |= {path.name: path for path in paths.values()}
                statics |= others
                whole.append(packed(dict(id=number, **{key: link[key] for key in ("cwd", "output", "arguments", "LIB", "LINK", "_LINK_")}, files=files,
                                  system=sorted({system[plain(name)]["path"] for name in link["system"]}),
                                  **({"ltcg": True} if link.get("ltcg") else {}),
                                  **{who: again.get(number, {}).get(who) or link[who] for who in ("link", "lld")})))
                continue
            left_out.append((triplet, port, re.split(r"[\\/]", link["output"])[-1], reason))
        if whole:
            kept[triplet, port] = dict(triplet=triplet, port=port, version=about["version"], license=about["license"], run=run,
                                       **({"static": sorted(statics)} if statics else {}),
                                       **tools_of(capture), links=whole)
    return kept, wanted, left_out


def text_of(unit):
    # What is the same for all links of a unit compresses well in one text.
    return json.dumps(unit, separators=(",", ":"), sort_keys=True, default=Facts.read).encode()


def microsoft_table(kept):
    """A row for each of Microsoft's files that a link needs, with the number of these links."""
    machines, needed = microsoft()[0], Counter()
    for unit in kept.values():
        for link in unit["links"]:
            for name in link["system"]:
                row = machines[machine_of(unit["triplet"])][plain(name)]
                needed[tuple(row[key] for key in ("path", "size", "sha256", "toolset", "sdk"))] += 1
    return [("path", "size", "sha256", "toolset", "sdk", "links"), *((*row, count) for row, count in sorted(needed.items(), key=lambda item: (item[0][0].lower(), item[0][2])))]


def stage(triplets):
    """Put the captures here into the store as `fetch` would, to replay them before they are published."""
    kept, wanted, left_out = chosen(vcpkg_tree(), triplets)
    store_files(wanted)
    for (triplet, port), unit in kept.items():
        write_unit(triplet, port, text_of(unit))
    (ROOT/"microsoft.csv").write_bytes(gzip.decompress(table(microsoft_table(kept))))
    print(f"{len(kept)} units with {sum(len(unit['links']) for unit in kept.values())} links; left out: {len(left_out)-1} rows")


def publish(place):
    """Write the dataset with all captures here to a directory. Packs of the revision before stay as they are and need not be there."""
    old, sums = CORPUS.before(place)
    tree = vcpkg_tree()
    kept, wanted, left_out = chosen(tree, texts=True)
    # A unit stays as the revision before has it, unless there is a capture here that adds something: another build
    # of the same has other objects, which would only make the dataset larger. Captures also expire.
    same, before = {}, old_tables(place, "units.jsonl.gz", "left-out.csv.gz")
    for row in json_lines(before[0]):
        now = kept.get((row["triplet"], row["port"]))
        if not now or now["version"] == row["version"] and len(now["links"]) <= row["links"] and now.get("static") == row.get("static"):
            same[row["triplet"], row["port"]] = row["record"]
    if same:
        source, records = CORPUS.source(place if (place/"SHA256SUMS").exists() else None), Texts()
        CORPUS.fetch(source, [old[record] for record in same.values()], records)
        for key, record in same.items():
            unit = json.loads(records[record])
            kept[key] = {**unit, "links": [packed(link) for link in unit["links"]]}
    # What was left out stays listed, too.
    head, *rows = left_out
    earlier = [tuple(row.values()) for row in csv.DictReader(io.StringIO(before[1]))]
    rows = [row for row in rows if row[2] != 0 or row[:2] not in {row[:2] for row in earlier}]
    now = {row[:2] for row in rows} | set(kept)
    left_out = [head, *sorted([tuple(map(str, row)) for row in rows if row[:2] not in same]+[row for row in earlier if row[:2] in same or row[:2] not in now])]
    needed = {sha for unit in kept.values() for link in unit["links"] for sha in link["files"].values()}
    wanted = {sha: path for sha, path in wanted.items() if sha in needed}
    store_files({sha: path for sha, path in wanted.items() if sha not in old})
    packs = Packs(CORPUS, place, old, level=12)
    rows, links = [], []
    for unit in (kept[key] for key in sorted(kept)):
        text = text_of(unit)
        record = hashlib.sha256(text).hexdigest()
        packs.add(record, "record", text=text)
        needs = dict.fromkeys(sha for link in unit["links"] for _, sha in sorted(link["files"].items()))
        for sha in needs:
            packs.add(sha, "file", blob(sha))
        rows.append(dict({key: value for key, value in unit.items() if key != "links"}, links=len(unit["links"]), files=len(needs), record=record))
        for link in unit["links"]:
            links.append(dict(triplet=unit["triplet"], port=unit["port"], id=link["id"], cwd=link["cwd"], output=link["output"], arguments=link["arguments"],
                              inputs=len(link["files"]), size=link["link"].bytes, lld_size=link["lld"] and link["lld"].bytes))
    index = packs.finish()
    ports = sorted({port for row in rows for port in (row["port"], *row.get("static", ()))})
    texts = copyrights(tree, ports)
    theirs = microsoft_table(kept)
    numbers = dict(ports=len({row["port"] for row in rows}), units=len(rows), links=len(links), files=sum(row["kind"] == "file" for row in index), theirs=len(theirs)-1,
                   stored=f"{sum(int(row['stored_size']) for row in index)/1e9:.1f}", plain=f"{sum(int(row['size']) for row in index)/1e9:.1f}",
                   triplets="\n".join(f"| {name} | {count} | {sum(row['links'] for row in rows if row['triplet'] == name)} |"
                                      for name, count in sorted(Counter(row["triplet"] for row in rows).items())),
                   licences="\n".join(f"| {port} | {texts[port]['version']} | {texts[port]['license']} |" for port in ports),
                   refused="\n".join(f"  | {port} | {reason.removeprefix('licence: ')} |" for port, reason in
                                     sorted({(row[1], row[3]) for row in left_out if row[3].startswith("licence: ")})))
    CORPUS.write(place, packs, sums, {
        "units.jsonl.gz": table(rows), "links.jsonl.gz": table(links), "microsoft.csv.gz": table(theirs), "left-out.csv.gz": table(left_out),
        "licenses.jsonl.gz": table(dict(port=port, **texts[port]) for port in ports),
        **{name: filled(HERE/"dataset"/name, numbers) for name in ("README.md", "LICENSES.md")}})
    print(f"{len(rows)} units of {numbers['ports']} ports, {len(links)} links and {len(index)} objects, {numbers['stored']} GB; "
          f"new packs: {len(packs.new)}; left out: {len(left_out)-1} rows")


def json_lines(text):
    return map(json.loads, text.splitlines())


def old_tables(place, *names):
    """The texts of tables of the revision before, which are empty if there is none."""
    if not (place/"SHA256SUMS").exists() and not CORPUS.pin.exists():
        return [""]*len(names)
    return list(CORPUS.source(place if (place/"SHA256SUMS").exists() else None).tables(*names))


# Fetching

def fetch(ports=(), triplets=(), place=None):
    """Get the links of some ports, or of all. Files that the store has are not fetched again. Returns the units."""
    source = CORPUS.source(place)
    objects, units = source.tables("objects.csv.gz", "units.jsonl.gz")
    objects, units = objects_in(objects), list(json_lines(units))
    if unknown := set(ports)-{row["port"] for row in units}:
        raise SystemExit(f"not in the dataset: {', '.join(sorted(unknown))}")
    wanted = [row for row in units if (not ports or row["port"] in ports) and (not triplets or row["triplet"] in triplets)]
    records = Texts()
    CORPUS.fetch(source, [objects[sha] for sha in {row["record"] for row in wanted if not has(row)}], records)
    kept = (read_unit(row["triplet"], row["port"]) for row in wanted if has(row))
    needed = {sha for unit in chain(map(json.loads, records.values()), kept) for link in unit["links"] for sha in link["files"].values()}
    count, total = CORPUS.fetch(source, [objects[sha] for sha in needed])
    for row in wanted:
        if not has(row):
            write_unit(row["triplet"], row["port"], records[row["record"]])
    theirs = ROOT/"microsoft.csv"
    theirs.write_text(next(source.tables("microsoft.csv.gz")))
    print(f"{len(wanted)} units with {sum(row['links'] for row in wanted)} links are ready; {count} files were fetched, {total/1e9:.2f} GB")
    return [(row["triplet"], row["port"]) for row in wanted]


def write_unit(triplet, port, text):
    path = unit_path(triplet, port)
    path.parent.mkdir(parents=True, exist_ok=True)
    own = path.with_name(f".{path.name}.{os.getpid()}")
    own.write_bytes(gzip.compress(text, 6, mtime=0))
    own.replace(path)


def has(row):
    path = unit_path(row["triplet"], row["port"])
    return path.exists() and hashlib.sha256(gzip.decompress(path.read_bytes())).hexdigest() == row["record"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    one = commands.add_parser("fetch", help="download recorded links from the dataset")
    one.add_argument("ports", nargs="*", help="ports, or all")
    one.add_argument("--triplet", action="append", default=[])
    one.add_argument("--from", dest="place", type=Path, help="a directory with the dataset (default: the pinned revision on Hugging Face)")
    one = commands.add_parser("collect", help="download the captures of the workflow's runs that have not expired")
    one.add_argument("runs", nargs="*", type=int, help="the runs' numbers, or all")
    one.add_argument("--triplet", action="append", default=[])
    one = commands.add_parser("stage", help="put the collected captures into the store, for `replay.py --here` before they are published")
    one.add_argument("--triplet", action="append", default=[])
    one = commands.add_parser("publish", help="write the captures here to a dataset's directory; new objects go to new packs")
    one.add_argument("directory", type=Path)
    one.add_argument("--upload", action="store_true", help=f"then check it, add it to {CORPUS.folder}/ on Hugging Face, which is public, and pin the new revision")
    one = commands.add_parser("check", help="look for Microsoft's files, secrets and personal data in a dataset's directory")
    one.add_argument("directory", type=Path)
    options = parser.parse_args()
    if options.command == "fetch":
        fetch(options.ports, options.triplet, options.place)
    elif options.command == "collect":
        collect(options.runs, options.triplet)
    elif options.command == "stage":
        stage(options.triplet)
    else:
        import check
        if options.command == "publish":
            options.directory.mkdir(parents=True, exist_ok=True)
            publish(options.directory)
        if options.command == "check" or options.upload:
            check.check(options.directory)
        if options.command == "publish" and options.upload:
            CORPUS.upload(options.directory)


if __name__ == "__main__":
    main()
