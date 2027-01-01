#!/usr/bin/env python3
"""The recorded links of Homebrew formulae as a dataset: collect, publish, check and fetch them. See README.md."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import csv
from functools import lru_cache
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
import time
import urllib.request

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent)]
sys.path.append(str(HERE.parent/"vcpkg-corpus"))
import licences
import machine
from corpus_store import Corpus, Facts, Packs, Texts, filled, fresh, objects_in, sha256, table

ROOT = Path(os.environ.get("HOMEBREW_CORPUS", Path.home()/"homebrew-corpus")).resolve()
TABLES = ("objects.csv.gz", "units.jsonl.gz", "links.jsonl.gz", "licenses.jsonl.gz", "apple.csv.gz", "left-out.csv.gz")
CONFIGS = ("release", "debug")
LICENCE_FILE = re.compile(r"(un)?licen[cs]e|copying|copyright|notice", re.I)
# Sources whose terms stand in a comment of a header: its place, and words of that comment.
IN_HEADER = {"lua": ("src/lua.h", "Permission is hereby granted"), "sqlite": ("sqlite3.h", "disclaims copyright")}
OTHER_TEXT = re.compile(r"authors|patents|credits", re.I)


def blob(sha):
    return ROOT/"cas"/sha[:2]/f"{sha}.zst"


CORPUS = Corpus("homebrew", HERE/"dataset.json", TABLES, ROOT/"work", lambda row: blob(row["sha256"]))


def json_lines(text):
    return map(json.loads, text.splitlines())


# What the guests recorded

def packed(unit):
    """A unit with the facts of its links compressed. `text_of` writes them out again."""
    return {**unit, "links": [{**link, "apple": Facts(link["apple"])} for link in unit["links"]]}


def units_here():
    """For each configuration and formula the capture with most links: the run, its directory and its record."""
    best = {}
    for path in sorted((ROOT/"captures").glob("*/brew-corpus-links-*/units/*.json")):
        unit = packed(json.loads(path.read_text(encoding="utf-8")))
        run = int(path.parts[-4])
        if unit["config"] not in CONFIGS or path.stem != unit["formula"] or not re.fullmatch(r"[a-z0-9][a-z0-9@+._-]*", unit["formula"]):
            raise SystemExit(f"{path} is not a capture")
        key, rank = (unit["config"], unit["formula"]), (len(unit["links"]), run)
        if key not in best or rank > best[key][0]:
            best[key] = rank, run, path.parent.parent, unit
    return {key: value[1:] for key, value in sorted(best.items())}


@lru_cache(None)
def formulae_of(run):
    """What Homebrew said of all formulae before a run built any."""
    return {row["name"]: row for row in json.loads((ROOT/"captures"/str(run)/"brew-corpus-formulae/formulae.json").read_bytes())}


def described(run, name, version):
    """What Homebrew said of a version of a formula: before this run, or else before another one, since a formula can change while a run builds."""
    others = sorted((int(path.parts[-3]) for path in (ROOT/"captures").glob("*/brew-corpus-formulae/formulae.json")), reverse=True)
    for number in (run, *others):
        info = formulae_of(number).get(name)
        if info and re.sub(r"_\d+$", "", version) == info["version"]:
            return info
    return formulae_of(run).get(name)


@lru_cache(None)
def apple_files(place):
    listed = json.loads(gzip.decompress((place/"system.json.gz").read_bytes()))
    return listed["files"]


def apple_digests():
    """The digests of all of Apple's files, and of the members of its libraries, on the machines of the captures."""
    files, members = set(), set()
    for path in (ROOT/"captures").glob("*/brew-corpus-links-*/system.json.gz"):
        listed = json.loads(gzip.decompress(path.read_bytes()))
        files |= {sha for _, sha in listed["files"].values()}
        members |= set(listed["members"])
    if len(files) < 1000 or len(members) < 100:
        raise SystemExit("the captures have no list of Apple's files")
    return files, members


# Sources and licences

def source_path(info):
    source = info["source"]
    name = re.sub(r"[^\w.+-]", "_", re.sub(r"/download$|\?.*", "", source["url"]).rsplit("/", 1)[-1])
    return ROOT/"sources"/f"{source['checksum'][:24]}-{name}"


def address(url):
    """Where a source is. Apache's addresses in Homebrew are those of a page that offers mirrors, and Savannah sends each request to any of many."""
    url = re.sub(r"^https://download(?:-mirror)?\.savannah\.(?:non)?gnu\.org/releases/", "https://mirror.accum.se/mirror/gnu.org/savannah/", url)
    return re.sub(r"^https://www\.apache\.org/dyn/closer\.(?:lua|cgi)\?(?:.*&)?path=/?([^&]+).*", r"https://archive.apache.org/dist/\1", url)


def mirrors(info):
    """The other addresses of a formula's source that its recipe names, which Homebrew tries after the first."""
    try:
        recipe = f"https://raw.githubusercontent.com/Homebrew/homebrew-core/{info['tap_git_head']}/{info['ruby_source_path']}"
        with urllib.request.urlopen(urllib.request.Request(recipe, headers={"User-Agent": "link-corpus"}), timeout=60) as answer:
            text = answer.read().decode()
    except Exception:       # Without the recipe, there is the first address.
        return []
    before, found, _ = text.partition(f'sha256 "{info["source"]["checksum"]}"')
    return re.findall(r'^\s*mirror "(https?://[^"]+)"', before[before.rfind('url "'):], re.M) if found else []


# Formulae whose source could not be fetched, though it may be there later.
UNREACHED = {}


def fetch_source(info, attempts=7):
    """Download a formula's source archive. The problem, or None. One that may pass is noted in `UNREACHED`."""
    if info["name"] in UNREACHED:
        return UNREACHED[info["name"]]
    source = info["source"] or {}
    if not re.fullmatch("[0-9a-f]{64}", source.get("checksum") or ""):
        return "its source has no checksum"
    path = source_path(info)
    if path.exists():
        return None
    path.parent.mkdir(parents=True, exist_ok=True)
    problem, gone, part = None, True, path.with_name(f".{path.name}.{os.getpid()}")
    places = [source["url"]]
    for attempt in range(attempts):
        # Each address twice, once with either program.
        place = places[attempt//2 % len(places)]
        url = address(place)
        try:
            if attempt % 2:     # Some servers refuse the TLS of Python's OpenSSL. Homebrew uses this program, too.
                subprocess.run(["/usr/bin/curl", "-fsSL", "--proto-redir", "=https,http", "-A", "link-corpus", "-m", "600", "-o", part, "--", url],
                               check=True, capture_output=True)
            else:
                request = urllib.request.Request(url, headers={"User-Agent": "link-corpus"})
                with urllib.request.urlopen(request, timeout=120) as answer, open(part, "wb") as file:
                    shutil.copyfileobj(answer, file)
            if sha256(part) == source["checksum"]:
                part.replace(path)
                return None
            # Once can be a download that was cut off.
            if problem == "its source has another checksum":
                break
            problem, gone = "its source has another checksum", True
        except Exception as error:      # also what http.client raises for an answer that is cut off
            problem = f"its source cannot be downloaded: {error}"
            if attempt == 0:
                places += mirrors(info)
            if getattr(error, "code", 0) in (401, 403, 404, 410):
                places.remove(place)
            if gone := not places:
                break
        time.sleep(2**attempt)
    part.unlink(missing_ok=True)
    if not gone:
        problem = UNREACHED[info["name"]] = f"{problem} (it may be there later)"
    print(f"{info['name']}: {problem}", flush=True)
    return problem


def fetch_sources(infos, attempts=7):
    """Download the source archives of different formulae, several at once, since some servers are slow. The problem of each, or None."""
    with ThreadPoolExecutor(12) as pool:
        return list(pool.map(lambda info: fetch_source(info, attempts), infos))


def licence_text(info):
    """The licence files at the top of a formula's source archive, one after the other, or None."""
    texts, real = {}, False
    try:
        for name, file in licences.members(source_path(info)):
            parts = name.removeprefix("./").split("/")[1:]
            header, words = IN_HEADER.get(info["name"], ("", ""))
            if "/".join(parts) == header != "":
                for comment in re.findall(r"/\*.*?\*/", file.read(2 << 20).decode("utf-8", "replace"), re.S):
                    if words in comment:
                        texts[header], real = comment, True
                continue
            if not parts or len(parts) > 2 or len(parts) == 2 and not re.fullmatch("licen[cs]es?|legal|docs?", parts[0], re.I):
                continue
            main = LICENCE_FILE.match(parts[-1].removeprefix(f"{info['name']}-")) or len(parts) == 2 and re.match("licen[cs]es?$", parts[0], re.I)
            if (main or OTHER_TEXT.match(parts[-1])) and not re.search(r"\.(c|h|cpp|py|sh|cmake|in|png|svg|js)$", parts[-1], re.I):
                data = file.read(2 << 20)
                if b"\0" not in data and data.strip():
                    texts["/".join(parts)] = data.decode("utf-8", "replace").replace("\r\n", "\n")
                    real = real or bool(main)
    except Exception as error:          # an archive that Python cannot read
        print(f"{info['name']}: {source_path(info).name} cannot be read: {error}")
        return None
    return "\n\n".join(f"{name}:\n\n{text}" for name, text in sorted(texts.items())) if real else None


@lru_cache(None)
def problem_of(run, name, version):
    """Why nothing that was built from a formula may be published, or None."""
    info = described(run, name, version)
    if not info or not licences.licence_is_free(info["license"]):
        return f"licence: {info['license'] or 'none named' if info else 'unknown formula'}"
    if re.sub(r"_\d+$", "", version) != info["version"]:
        return f"{name} {version} was built, but Homebrew described {info['version']}"
    if problem := fetch_source(info):
        return f"{name}: {problem}"
    return None if licence_text(info) else f"{name}: no licence file at the top of its source"


# Publishing

# A build directory, which debug information and assertions name.
BUILT_FROM = re.compile(rb"/private/tmp/(?:s-\w+/)?([a-z0-9][a-z0-9@+._-]*?)-\d{8}-\d+-\w+/")


@lru_cache(None)
def look(path):
    """What kind of input a captured file is, and the formulae whose build directories it names."""
    data = path.read_bytes()
    return machine.kind_of(data), frozenset(name.decode() for name in BUILT_FROM.findall(data))


def chosen():
    """The units that may be published, the captured file for each hash, and rows for what is left out."""
    kept, wanted, left_out = {}, {}, [("config", "formula", "links", "reason")]
    digests, _ = apple_digests()
    units = units_here()
    # Ahead of `problem_of`, which asks for one after the other.
    built = {use for (_, formula), (run, _, unit) in units.items() for use in ((run, formula, unit["version"]), *((run, *use) for link in unit["links"] for use in link["uses"].items()))}
    infos = [(described(*use), use[2]) for use in built]
    fetch_sources({info["source"]["checksum"]: info for info, version in infos if info and licences.licence_is_free(info["license"])
                   and re.sub(r"_\d+$", "", version) == info["version"] and (info["source"] or {}).get("checksum")}.values())
    for (config, formula), (run, place, unit) in units.items():
        if problem := problem_of(run, formula, unit["version"]):
            left_out.append((config, formula, len(unit["links"]), problem))
            continue
        for (output, reason), count in sorted(Counter((os.path.basename(output), re.sub(r"(cannot be repeated: \w+).*", r"\1", reason, flags=re.S))
                                                      for output, reason in unit["left_out"]).items()):
            left_out.append((config, formula, output, reason if count == 1 else f"{reason} ({count} times)"))
        links, uses, apple = [], {}, apple_files(place)
        for link in unit["links"]:
            paths = {sha: place/"files"/sha[:2]/sha for sha in link["files"].values()}
            system = sorted({name if name in apple else real for real, name in link["system"]})
            if problem := next(filter(None, (problem_of(run, *use) for use in sorted(link["uses"].items()))), None):
                reason = f"another formula's library: {problem}"
            elif unknown := [name for name in system if name not in apple]:
                reason = f"needs a file that is not in the list of Apple's: {', '.join(unknown[:3])}"
            elif not all(re.fullmatch("[0-9a-f]{64}", sha) and path.is_file() for sha, path in paths.items()):
                reason = "an input is not in the capture"
            elif not machine.fit(link, lambda sha: look(paths[sha])[0]):
                reason = "an input is a program that is not the plugin's host, for another processor or of an unknown kind"
            # A library can hold code of a formula that the link does not name, such as GCC's runtime.
            elif shut := sorted(name for name in set().union(*(look(path)[1] for path in paths.values())) if not licences.licence_is_free(formulae_of(run).get(name, {}).get("license"))):
                reason = f"an input has code that was built from {', '.join(shut)}"
            elif not digests.isdisjoint(paths):
                reason = "an input is a file of Apple's"
            else:
                wanted |= paths
                uses |= link["uses"]
                links.append({**{key: link[key] for key in ("id", "cwd", "output", "arguments", "env", "files", "debug", "apple")}, "system": system})
                continue
            left_out.append((config, formula, os.path.basename(link["output"]), reason))
        if config == "debug" and not any(link["debug"] for link in links):
            left_out.append((config, formula, len(links), "a debug build without debug information"))
        elif links:
            kept[config, formula] = dict(config=config, formula=formula, version=unit["version"], license=described(run, formula, unit["version"])["license"], run=run,
                                         uses=dict(sorted(uses.items())), tools=unit["tools"], links=links, build_type=unit.get("build_type", config),
                                         apple={name: apple[name] for name in sorted({name for link in links for name in link["system"]})})
    return kept, wanted, left_out


def store_files(wanted):
    """Compress captured files into the store."""
    def take(item):
        sha, path = item
        blob(sha).parent.mkdir(parents=True, exist_ok=True)
        own = blob(sha).with_name(f".{sha}.{os.getpid()}")
        subprocess.run(["zstd", "-q", "-12", "-T1", "-f", "-o", own, path], check=True)
        own.replace(blob(sha))
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        list(pool.map(take, ((sha, path) for sha, path in wanted.items() if not blob(sha).exists())))


def text_of(unit):
    return json.dumps(unit, separators=(",", ":"), sort_keys=True, default=Facts.read).encode()


def apple_table(kept):
    """A row for each of Apple's files that a link needs, with the number of these links."""
    needed = Counter((name, *unit["apple"][name], unit["tools"]["clt"]) for unit in kept.values() for link in unit["links"] for name in link["system"])
    return [("path", "size", "sha256", "clt", "links"), *((*row, count) for row, count in sorted(needed.items()))]


def licence_rows(kept, before):
    """The version, licence, source and licence text of each formula that an object was made of."""
    rows = {}
    for unit in kept.values():
        for name, version in {unit["formula"]: unit["version"], **unit["uses"]}.items():
            if (name, version) in before:
                rows[name, version] = before[name, version]
            elif (name, version) not in rows:
                info = described(unit["run"], name, version)
                rows[name, version] = dict(formula=name, version=version, license=info["license"], homepage=info["homepage"], source=info["source"]["url"],
                                           sha256=info["source"]["checksum"], recipe=info["ruby_source_path"], homebrew_core=info["tap_git_head"], text=licence_text(info))
    return [rows[key] for key in sorted(rows)]


def publish(place):
    """Write the dataset with all captures here to a directory. Packs of the revision before stay as they are."""
    old, sums = CORPUS.before(place)
    kept, wanted, left_out = chosen()
    new_out = left_out[1:]
    # A server can be gone for a while. When there are more, or when many links need it, the fault may be here, and nothing may go unnoticed.
    if lost := [row for row in new_out if "(it may be there later)" in row[3]]:
        print(f"UNREACHED: {' '.join(sorted(UNREACHED))}, for which {len(lost)} rows are left out. Capture these formulae again: {' '.join(sorted({row[1] for row in lost}))}")
        if len(UNREACHED) > 3 or len(lost) > 20:
            raise SystemExit("too many sources cannot be downloaded")
    before = {}
    if old:
        source = CORPUS.source(place if (place/"SHA256SUMS").exists() else None)
        units, texts, earlier = source.tables("units.jsonl.gz", "licenses.jsonl.gz", "left-out.csv.gz")
        before = {(row["formula"], row["version"]): row for row in json_lines(texts)}
        # A unit stays as it is, unless a capture here has another version or more links.
        same = {}
        for row in json_lines(units):
            now = kept.get((row["config"], row["formula"]))
            if not now or now["version"] == row["version"] and len(now["links"]) <= row["links"]:
                same[row["config"], row["formula"]] = row["record"]
        records = Texts()
        CORPUS.fetch(source, [old[record] for record in same.values()], records)
        kept |= {key: packed(json.loads(records[record])) for key, record in same.items()}
        head, *rows = left_out
        earlier = [tuple(row.values()) for row in csv.DictReader(io.StringIO(earlier))]
        now = {row[:2] for row in rows}
        left_out = [head, *[row for row in rows if row[:2] not in same], *[row for row in earlier if row[:2] in same or row[:2] not in now and row[:2] not in kept]]
    left_out = [left_out[0], *sorted({tuple(map(str, row)) for row in left_out[1:]})]
    needed = {sha for unit in kept.values() for link in unit["links"] for sha in link["files"].values()}
    store_files({sha: path for sha, path in wanted.items() if sha in needed and sha not in old})
    packs = Packs(CORPUS, place, old, level=12)
    rows, links = [], []
    for key in sorted(kept):
        unit = kept[key]
        text = text_of(unit)
        record = hashlib.sha256(text).hexdigest()
        packs.add(record, "record", text=text)
        needs = dict.fromkeys(sha for link in unit["links"] for _, sha in sorted(link["files"].items()))
        for sha in needs:
            packs.add(sha, "file", blob(sha))
        rows.append({**{key: value for key, value in unit.items() if key not in ("links", "apple")}, "links": len(unit["links"]),
                     "debug_links": sum(bool(link["debug"]) for link in unit["links"]), "files": len(needs), "record": record})
        links += [dict(config=unit["config"], formula=unit["formula"], id=link["id"], cwd=link["cwd"], output=link["output"], arguments=link["arguments"],
                       kind=link["apple"].filetype, inputs=len(link["files"]), debug_inputs=link["debug"], size=link["apple"].bytes) for link in unit["links"]]
    index = packs.finish()
    texts, theirs = licence_rows(kept, before), apple_table(kept)
    count = lambda name: [row for row in rows if row["config"] == name]
    numbers = dict(formulae=len({row["formula"] for row in rows}), units=len(rows), links=len(links), files=sum(row["kind"] == "file" for row in index), theirs=len(theirs)-1,
                   stored=f"{sum(int(row['stored_size']) for row in index)/1e9:.2f}", plain=f"{sum(int(row['size']) for row in index)/1e9:.2f}",
                   configs="\n".join(f"| {name} | {len(count(name))} | {sum(row['links'] for row in count(name))} | {sum(row['debug_links'] for row in count(name))} |" for name in CONFIGS),
                   tools="\n".join(f"- {line}" for line in sorted({f"macOS {t['macos']}, Command Line Tools {t['clt']}, {t['ld']}, {t['clang']}" for t in (row["tools"] for row in rows)})),
                   licences="\n".join(f"| {row['formula']} | {row['version']} | {row['license']} |" for row in texts))
    CORPUS.write(place, packs, sums, {
        "units.jsonl.gz": table(rows), "links.jsonl.gz": table(links), "apple.csv.gz": table(theirs), "left-out.csv.gz": table(left_out), "licenses.jsonl.gz": table(texts),
        **{name: filled(HERE/"dataset"/name, numbers) for name in ("README.md", "LICENSES.md")}})
    print(f"{len(rows)} units of {numbers['formulae']} formulae, {len(links)} links and {len(index)} objects, {numbers['stored']} GB; "
          f"new packs: {len(packs.new)}; left out: {len(left_out)-1} rows")
    for (config, formula, reason), count in sorted(Counter((config, formula, reason) for config, formula, _, reason in new_out).items()):
        print(f"  left out of {config} {formula}: {count} times {reason[:200]}")


# Fetching

def fetch(formulae=(), configs=(), place=None):
    """Get the links of some formulae, or of all. Files that the store has are not fetched again. Returns the units."""
    source = CORPUS.source(place)
    objects, units = source.tables("objects.csv.gz", "units.jsonl.gz")
    objects, units = objects_in(objects), list(json_lines(units))
    if unknown := set(formulae)-{row["formula"] for row in units}:
        raise SystemExit(f"not in the dataset: {', '.join(sorted(unknown))}")
    records = {}
    CORPUS.fetch(source, [objects[row["record"]] for row in units if (not formulae or row["formula"] in formulae) and (not configs or row["config"] in configs)], records)
    found = [json.loads(text) for text in records.values()]
    needed = {sha for unit in found for link in unit["links"] for sha in link["files"].values()}
    count, total = CORPUS.fetch(source, [objects[sha] for sha in needed])
    print(f"{len(found)} units with {sum(len(unit['links']) for unit in found)} links are ready; {count} files were fetched, {total/1e9:.2f} GB")
    return sorted(found, key=lambda unit: (unit["formula"], unit["config"]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    one = commands.add_parser("fetch", help="download recorded links from the dataset")
    one.add_argument("formulae", nargs="*")
    one.add_argument("--config", action="append", choices=CONFIGS, default=[])
    one.add_argument("--from", dest="place", type=Path, help="a directory with the dataset (default: the pinned revision on Hugging Face)")
    one = commands.add_parser("publish", help="write the captures here to a dataset's directory; new objects go to new packs")
    one.add_argument("directory", type=Path)
    one = commands.add_parser("check", help="look for Apple's files, secrets and personal data in a dataset's directory")
    one.add_argument("directory", type=Path)
    one = commands.add_parser("upload", help=f"add what `guests.py pack` checked to {CORPUS.folder}/ on Hugging Face, which is public, and pin it")
    one.add_argument("directory", type=Path)
    options = parser.parse_args()
    if options.command == "fetch":
        fetch(options.formulae, options.config, options.place)
    elif options.command == "upload":
        CORPUS.upload(options.directory)
    elif options.command == "publish":
        options.directory.mkdir(parents=True, exist_ok=True)
        publish(options.directory)
    else:
        import inspect_dataset
        inspect_dataset.check(options.directory)


if __name__ == "__main__":
    main()
