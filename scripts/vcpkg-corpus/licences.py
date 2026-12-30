#!/usr/bin/env python3
"""The licence, copyright text and source archives of vcpkg ports, read from their portfiles.

Nothing of vcpkg, of a port or of an archive runs, and no archive is unpacked to disk. Needs only Python's standard library.
A port can name features, as in `sqlite3[tool]`; without any it has its default ones.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import tarfile
import time
import tomllib
import urllib.error
import urllib.request
import zipfile

CHUNK = 1 << 20
FILE_LIMIT = 16 << 20       # of a file that a portfile reads
ARCHIVE_LIMIT = 16 << 30    # of an archive's files together, against bombs


# Licences

# Beyond the GPL and MPL families: other copyleft, share-alike, non-commercial and source-available licences, and names that say nothing.
NOT_FREE = re.compile(r"[AL]?GPL|MPL|GFDL|SSPL|EUPL|EPL|CDDL|CPL|CPAL|OSL|MS-RL|BUSL|CC-BY-.*(NC|SA|ND)|LicenseRef|DocumentRef|"
                      r"(unknown|other|none|null|noassertion|proprietary|custom)$", re.I)


def licence_is_free(expression):
    """Whether an SPDX expression lets us publish binaries without the duties of a copyleft licence. What does not parse is not free."""
    tokens = re.findall(r"[()]|[^\s()]+", expression or "")[::-1]

    def either():
        free = both()
        while tokens and tokens[-1].upper() == "OR":
            tokens.pop()
            free = both() or free
        return free

    def both():
        free = one()
        while tokens and tokens[-1].upper() == "AND":
            tokens.pop()
            free = one() and free
        return free

    def one():
        token = tokens.pop()
        if token == "(":
            free = either()
            if tokens.pop() != ")":
                raise ValueError(expression)
            return free
        if not re.fullmatch(r"[\w.:+-]+", token) or token.upper() in ("AND", "OR", "WITH"):
            raise ValueError(expression)
        if tokens and tokens[-1].upper() == "WITH":     # an exception does not change the family
            del tokens[-1]
            if not re.fullmatch(r"[\w.:+-]+", tokens.pop()):
                raise ValueError(expression)
        return not NOT_FREE.match(token)

    try:
        free = either()
        return free and not tokens
    except (IndexError, ValueError):
        return False


# Ports that name no licence, whose terms someone has read.
REVIEWED = tomllib.loads(Path(__file__).with_name("licences.toml").read_text(encoding="utf-8"))


def reviewed(port, version, copyright=None, features=()):
    """The entry of licences.toml, if it holds for this version, these features and this installed copyright file (its bytes)."""
    entry = REVIEWED.get(port)
    if not entry or entry["version"] != version or not set(features) <= set(entry["features"]):
        return None
    return entry if copyright is None or hashlib.sha256(copyright).hexdigest() == entry["copyright"] else None


def version_of(manifest):
    version = next(manifest[k] for k in ("version", "version-semver", "version-date", "version-string") if k in manifest)
    return f"{version}#{manifest['port-version']}" if manifest.get("port-version") else version


BUILT_FROM = re.compile(rb"[\\/]buildtrees[\\/]+([a-z0-9-]+)[\\/]", re.I)


def built_from(data):
    """The ports whose build directories an object or a library names. An import library names none."""
    return {name.decode().lower() for name in set(BUILT_FROM.findall(data))}


# Portfiles

TOKEN = re.compile(r'\s+|#\[(?P<c>=*)\[.*?\](?P=c)\]|#[^\n]*|\[(?P<e>=*)\[\n?(?P<raw>.*?)\](?P=e)\]|"(?P<text>(?:[^"\\]|\\.)*)"|'
                   r'(?P<paren>[()])|(?P<word>(?:[^\s()#"\\]|\\.)+)', re.S)
# A build of a port for Windows' desktop, with the features that `Portfile` has, does not enter these blocks. It is taken to enter all others.
NOT_TAKEN = re.compile(r'\s*(?:VCPKG_TARGET_IS_(?!WINDOWS)|VCPKG_DETECTED_CMAKE_ANDROID|"?(?P<feature>[\w-]+)"? IN_LIST FEATURES)(?!.*\bOR\b)', re.S)
ESCAPES = {"n": "\n", "t": "\t", "r": "\r"}
KEYWORDS = set("OUT_SOURCE_PATH REPO REF SHA512 HEAD_REF PATCHES GITLAB_URL GITHUB_HOST FILENAME URLS ARCHIVE COMMENT FILE_LIST DESTINATION RENAME "
               "FILE_DISAMBIGUATOR AUTHORIZATION_TOKEN WORKING_DIRECTORY SOURCE_BASE HEADERS NO_REMOVE_ONE_LEVEL".split())

# Files with the terms or the holders, for ports whose installed text only refers to them, and for giflib what stands in its files' heads.
MORE = {
    "bullet3": ["<0>/AUTHORS.txt"],
    "liblzma": ["<0>/COPYING.0BSD"],
    "libjpeg-turbo": ["<0>/README.ijg"],
    "opencv4": ["<0>/COPYRIGHT", "<0>/modules/core/3rdparty/SoftFloat/COPYING.txt", "<0>/modules/features2d/3rdparty/mscr/chi_table_LICENSE.txt",
                "<0>/modules/features2d/src/kaze/LICENSE.KAZE", "<0>/modules/features2d/src/kaze/LICENSE.AKAZE"],
    "pcre2": ["<0>/LICENCE.md", "<1>/LICENSE"],
}
GIFLIB = ("Copyright (C) Eric S. Raymond <esr@thyrsus.com>\n(C) Copyright 1989 Gershon Elber\n"
          "Copyright (C) 2008 Otto Moerbeek <otto@drijf.net>\n\n")


def commands(text):
    """The commands of a CMake file: the name, and arguments as (kind, text)."""
    name, arguments, depth, at = None, [], 0, 0
    while at < len(text):
        match = TOKEN.match(text, at)
        if not match:
            raise ValueError(f"cannot parse {text[at:at + 40]!r}")
        at = match.end()
        kind = match.lastgroup
        if kind == "paren" and match["paren"] == "(":
            depth += 1
            if depth == 1:
                arguments = []
                continue
        elif kind == "paren":
            depth -= 1
            if not depth:
                yield name.lower(), arguments
                continue
        elif kind == "word" and not depth:
            name = match["word"]
        if kind in ("raw", "text", "paren", "word") and depth:
            arguments.append((kind, match[kind]))


def grouped(arguments):
    """Arguments by the keyword before them."""
    groups, key = {None: []}, None
    for argument in arguments:
        if argument in KEYWORDS:
            key = argument
            groups[key] = []
        else:
            groups[key].append(argument)
    return groups


class Portfile:
    """What a portfile downloads and installs as `copyright`. `read` gives the text of a file of a source or of the port, or None.

    In values, `<N>` stands for the file of source N, and `<N>/` for the directory that it unpacks to.
    """

    def __init__(self, tree, port, read=None):
        self.name, _, features = port.partition("[")
        self.tree, self.place, self.read = tree, Path(tree) / "ports" / self.name, read
        self.manifest = json.loads((self.place / "vcpkg.json").read_text(encoding="utf-8"))
        self.version = next(self.manifest[k] for k in ("version", "version-semver", "version-date", "version-string") if k in self.manifest)
        defaults = [f if isinstance(f, str) else f["name"] for f in self.manifest.get("default-features", [])]
        self.features = {f.strip() for f in features.rstrip("]").split(",") if f.strip()} | set(defaults)
        self.sources, self.copyright, self.problems, self.written = [], None, [], {}
        self.values = {"VERSION": self.version, "PORT": self.name, "CMAKE_CURRENT_LIST_DIR": "<port>", "CURRENT_PORT_DIR": "<port>"}
        blocks, function = [], False
        for name, arguments in commands((self.place / "portfile.cmake").read_text(encoding="utf-8")):
            if name in ("function", "macro", "endfunction", "endmacro"):
                function = not name.startswith("end")
            elif name in ("if", "elseif", "else", "endif"):
                if name != "if":
                    blocks.pop()
                if name != "endif":
                    match = NOT_TAKEN.match(" ".join(f'"{a}"' if kind == "text" else a for kind, a in arguments))
                    blocks.append(not match or match["feature"] in self.features)
            elif all(blocks) and not function and (handler := getattr(self, f"on_{name}", None)):
                handler(self.expand(arguments))

    def expand(self, arguments):
        """Values of arguments. A variable without a value stays as it is."""
        out = []
        for kind, text in arguments:
            if kind != "raw":
                text = re.sub(r"\\(.)|\$\{([\w-]+)\}", lambda m: self.values.get(m[2], m[0]) if m[2] else ESCAPES.get(m[1], m[1]), text, flags=re.S)
            out += [part for part in text.split(";") if part] if kind == "word" else [text]
        return out

    def contents(self, path):
        if path in self.written:
            return self.written[path]
        if not self.read or not path.startswith("<"):   # what the build makes
            return None
        text = self.read(self, path)
        if text is None:
            self.problems.append(f"cannot read {path}")
        return text

    def on_set(self, arguments):
        if arguments:
            self.values[arguments[0]] = ";".join(a for a in arguments[1:] if a != "PARENT_SCOPE")

    def on_list(self, arguments):
        if arguments[0] == "APPEND":
            self.values[arguments[1]] = ";".join(filter(None, [self.values.get(arguments[1], ""), *arguments[2:]]))

    def on_string(self, arguments):
        verb, *rest = arguments
        if verb == "APPEND":
            self.values[rest[0]] = self.values.get(rest[0], "") + "".join(rest[1:])
        elif verb == "REPLACE":
            self.values[rest[2]] = "".join(rest[3:]).replace(rest[0], rest[1])
        elif verb == "REGEX" and rest[0] in ("REPLACE", "MATCH"):
            try:
                pattern = re.compile(rest[1], re.S)
            except re.error:
                return
            if rest[0] == "REPLACE":
                self.values[rest[3]] = pattern.sub(lambda m: re.sub(r"\\(\d)", lambda d: m[int(d[1])] or "", rest[2]), "".join(rest[4:]))
            elif match := pattern.search("".join(rest[3:])):
                self.values |= {rest[2]: match[0]} | {f"CMAKE_MATCH_{n}": match[n] or "" for n in range(1 + pattern.groups)}

    def on_file(self, arguments):
        verb, *rest = arguments
        if verb == "READ":
            if (text := self.contents(rest[0])) is None:
                self.values.pop(rest[1], None)
            else:
                self.values[rest[1]] = text
        elif verb == "WRITE":
            self.written[rest[0]] = "".join(rest[1:])
            if rest[0].endswith(f"/share/{self.name}/copyright"):
                self.copyright = self.written[rest[0]]
        elif verb == "INSTALL":
            groups = grouped(rest)
            if groups.get("RENAME") == ["copyright"]:
                self.install(groups[None])

    def on_configure_file(self, arguments):
        if len(arguments) > 1 and arguments[1].endswith(f"/share/{self.name}/copyright"):
            self.install(arguments[:1])

    def on_vcpkg_install_copyright(self, arguments):
        groups = grouped(arguments)
        self.install(groups["FILE_LIST"], "".join(groups.get("COMMENT", [])))

    def install(self, paths, comment=""):
        """As vcpkg_install_copyright does it."""
        texts = [(PurePosixPath(path).name, self.contents(path)) for path in paths]
        if self.read:
            self.problems += [f"no text for {name}" for name, text in texts if text is None]
        texts = [(name, text) for name, text in texts if text is not None]
        text = texts[0][1] if len(paths) == 1 and texts else "".join(f"{name}:\n\n{text}\n\n" for name, text in texts)
        self.copyright = f"{comment}\n\n{text}" if comment and text else text

    def source(self, urls, sha512):
        if "${" in "".join(urls) or not re.fullmatch(r"[0-9a-fA-F]{128}", sha512):
            self.problems.append(f"cannot resolve the source {urls[0]}")
        self.sources.append({"url": urls[0], "sha512": sha512.lower(), "mirrors": urls[1:]})
        return f"<{len(self.sources) - 1}>"

    def on_vcpkg_download_distfile(self, arguments):
        groups = grouped(arguments[1:])     # the variable can have a keyword's name
        self.values[arguments[0]] = self.source(groups["URLS"], groups["SHA512"][0])

    def on_vcpkg_extract_source_archive(self, arguments):
        self.values[arguments[0]] = grouped(arguments[1:])["ARCHIVE"][0]

    def on_vcpkg_extract_source_archive_ex(self, arguments):
        groups = grouped(arguments)
        self.values[groups["OUT_SOURCE_PATH"][0]] = groups["ARCHIVE"][0]

    def repository(self, arguments, url):
        groups = {key: value[0] for key, value in grouped(arguments).items() if value}
        if "SHA512" not in groups:
            return      # only for vcpkg's --head
        self.values[groups["OUT_SOURCE_PATH"]] = self.source([url(groups)], groups["SHA512"])

    def on_vcpkg_from_github(self, arguments):
        self.repository(arguments, lambda g: f"{g.get('GITHUB_HOST', 'https://github.com')}/{g['REPO']}/archive/{g['REF']}.tar.gz")

    def on_vcpkg_from_gitlab(self, arguments):
        self.repository(arguments, lambda g: f"{g['GITLAB_URL'].rstrip('/')}/{g['REPO']}/-/archive/{g['REF']}/"
                                             f"{g['REPO'].split('/')[-1]}-{g['REF']}.tar.gz")

    def on_vcpkg_from_sourceforge(self, arguments):
        self.repository(arguments, lambda g: "/".join(["https://sourceforge.net/projects", g["REPO"].replace("/", "/files/") if "/" in g["REPO"]
                                                       else g["REPO"] + "/files", *([g["REF"]] if "REF" in g else []), g["FILENAME"], "download"]))

    def on_boost_configure_and_install(self, _):
        """It installs the copyright of boost-cmake, which is a download of that port."""
        common = Portfile(self.tree, "boost-cmake")
        source = next(s for s in common.sources if "LICENSE" in s["url"])
        self.install([self.source([source["url"], *source["mirrors"]], source["sha512"])])


def about(tree, port):
    """The version, licence, homepage and sources of a port, without any download."""
    portfile = Portfile(tree, port)
    manifest, licence = portfile.manifest, portfile.manifest.get("license")
    features = manifest.get("features", {})
    own = {features[f]["license"] for f in portfile.features if (features[f].get("license") if f in features else None)}
    if licence and own:
        licence = " AND ".join(part if re.fullmatch(r"\S+", part) else f"({part})" for part in [licence, *sorted(own)])
    version = version_of(manifest)
    entry = None if licence else reviewed(portfile.name, version)
    return {"version": version, "license": entry["license"] if entry else licence, **({"reviewed": entry["read"]} if entry else {}),
            "homepage": manifest.get("homepage"), "sources": portfile.sources, "problems": portfile.problems}


# Downloads

def cached(source, cache):
    """Where a source is or will be. A file has this name only after its digest matched."""
    name = re.sub(r"/download$|\?.*", "", source["url"]).rsplit("/", 1)[-1]
    return Path(cache) / f"{source['sha512'][:24]}-{re.sub(r'[^\w.+-]', '_', name)}"


# Some servers refuse the name that Python gives itself.
AGENT = {"User-Agent": "link-corpus"}


def fetch(source, cache, attempts=4):
    """Download a source. The problem, or None. A refusal is final: no mirror and no second attempt."""
    path, problem = cached(source, cache), None
    if path.exists():
        return None
    part = path.with_name(f".{path.name}.{os.getpid()}")
    try:
        for url in [source["url"], *source.get("mirrors", [])]:
            for attempt in range(attempts):
                try:
                    digest = hashlib.sha512()
                    with urllib.request.urlopen(urllib.request.Request(url, headers=AGENT), timeout=120) as answer, open(part, "wb") as file:
                        while data := answer.read(CHUNK):
                            digest.update(data)
                            file.write(data)
                    if digest.hexdigest() == source["sha512"]:
                        part.replace(path)
                        return None
                    problem = f"{url}: another SHA-512, {digest.hexdigest()[:24]}..."
                    break
                except Exception as error:      # also what http.client raises for an answer that is cut off
                    problem = f"{url}: {error}"
                    if getattr(error, "code", 0) in (401, 403, 407) or re.search(r"Tunnel connection failed: 40[37]", str(error)):
                        return f"refused: {problem}"
                    if getattr(error, "code", 0) in (404, 410):
                        break
                    time.sleep(2 ** attempt if attempt + 1 < attempts else 0)
        return problem
    finally:
        part.unlink(missing_ok=True)


def lasting(problem):
    """Whether a problem of `fetch` will be there the next time, too."""
    return bool(re.search(r"another SHA-512|HTTP Error (401|403|404|410)", problem))


def fetch_sources(sources, cache, workers=4):
    """Download what is not there yet. A problem for each SHA-512 that has one."""
    Path(cache).mkdir(parents=True, exist_ok=True)
    unique = {source["sha512"]: source for source in sources}
    with ThreadPoolExecutor(workers) as pool:
        return {key: problem for key, problem in zip(unique, pool.map(lambda s: fetch(s, cache), unique.values())) if problem}


# Archives

def members(path):
    """(name, open file) of each file of an archive. A download that is no archive is one file, without a name."""
    with open(path, "rb") as file:
        magic = file.read(4)
    if magic == b"PK\3\4":
        with zipfile.ZipFile(path) as archive:
            for info in archive.infolist():
                if not info.is_dir():
                    with archive.open(info) as file:
                        yield info.filename, file
        return
    try:
        archive = tarfile.open(path)
    except tarfile.ReadError:
        with (gzip.open if magic[:2] == b"\x1f\x8b" else open)(path, "rb") as file:
            yield "", file
        return
    with archive:
        for info in archive:
            if info.isreg():
                yield info.name, archive.extractfile(info)
            elif info.issym():      # its target, for a licence that is a link
                yield info.name, io.BytesIO(b"\0link " + info.linkname.encode("utf-8", "replace"))


LICENCE_NAME = re.compile(r"(?:(?:un)?licen[cs]e|copying|copyright|notice)(?:[._-][\w.-]*)?", re.I)


def top_directory(path):
    """The only directory at the top of an archive, which vcpkg leaves out, or nothing."""
    names = [name.removeprefix("./") for name, _ in members(path)]
    tops = {name.split("/")[0] for name in names}
    return f"{tops.pop()}/" if len(tops) == 1 and all("/" in name for name in names) else ""


def read_source(path, name, hops=3):
    """The bytes of one file of an archive, by its name in the directory that vcpkg unpacks to. None without such a file."""
    top = top_directory(path) if name else ""
    for found, file in members(path):
        if found.removeprefix("./") == top + name:
            data = file.read(FILE_LIMIT + 1)
            if data.startswith(b"\0link ") and hops:
                target = os.path.normpath(os.path.join(os.path.dirname(name), data[6:].decode("utf-8", "replace")))
                return read_source(path, target, hops - 1)
            return data if len(data) <= FILE_LIMIT else None
    return None


def top_licences(path):
    """The licence files at the top of a source, one after the other, or None."""
    top, texts = top_directory(path), {}
    for found, file in members(path):
        name = found.removeprefix("./").removeprefix(top)
        if LICENCE_NAME.fullmatch(name):
            data = file.read(FILE_LIMIT + 1)
            if data.strip() and b"\0" not in data and len(data) <= FILE_LIMIT:
                texts[name] = data.decode("utf-8", "replace").removeprefix("\ufeff").replace("\r\n", "\n")
    return "\n\n".join(f"{name}:\n\n{text}" for name, text in sorted(texts.items())) or None


def copyright_text(tree, port, cache):
    """The text that vcpkg would install as `copyright`, with what MORE adds, and problems. Patches are not applied.

    Some portfiles leave it to the port's own build, or name it in a way that `Portfile` does not follow. Then it is what stands at the top of the first source."""
    def read(portfile, path):
        head, _, name = path.partition("/")
        if head == "<port>":
            file = (portfile.place / name).resolve()
            data = file.read_bytes() if file.is_relative_to(portfile.place.resolve()) and file.is_file() else None
        else:
            file = cached(portfile.sources[int(head.strip("<>"))], cache)
            data = read_source(file, name) if file.exists() else None
        if data is None:
            return None
        try:
            text = data.decode("utf-8-sig")
        except UnicodeDecodeError:
            text = data.decode("latin-1")
        return text.replace("\r\n", "\n")

    portfile = Portfile(tree, port, read)
    if portfile.copyright:
        more = [(path, portfile.contents(path)) for path in MORE.get(portfile.name, [])]
        portfile.copyright += "".join(f"\n\n{PurePosixPath(path).name}:\n\n{text}" for path, text in more if text)
        if portfile.name == "giflib":
            portfile.copyright = GIFLIB + portfile.copyright
    if not (portfile.copyright or "").strip() and portfile.sources and (first := cached(portfile.sources[0], cache)).exists():
        portfile.copyright = top_licences(first)
    return portfile.copyright, portfile.problems + ([] if (portfile.copyright or "").strip() else ["no copyright text"])


def text_in_sources(tree, port, cache, needles):
    """Which of these byte strings occur, as they are or in UTF-16LE, in a file of the port's sources or of its own directory.

    Also the URLs of sources that are not in the cache, and so not searched. Archives in archives are not searched either.
    """
    portfile = Portfile(tree, port)
    left = {needle: (needle, needle.decode("utf-8", "surrogateescape").encode("utf-16-le", "surrogatepass")) for needle in needles if needle}
    overlap, found = max((len(forms[1]) for forms in left.values()), default=0), set()

    def search(file):
        size, tail = 0, b""
        while left and (data := file.read(CHUNK)):
            size += len(data)
            data = tail + data
            for needle in [n for n, forms in left.items() if any(form in data for form in forms)]:
                found.add(needle)
                del left[needle]
            tail = data[-overlap:]
        return size

    for path in sorted(p for p in portfile.place.rglob("*") if p.is_file()):
        with open(path, "rb") as file:
            search(file)
    there = [source for source in portfile.sources if cached(source, cache).exists()]
    for source in there:
        total = 0
        for _, file in members(cached(source, cache)) if left else ():
            total += search(file)
            if total > ARCHIVE_LIMIT:
                raise ValueError(f"{source['url']} unpacks to too much")
            if not left:
                break
    return found, [source["url"] for source in portfile.sources if source not in there]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--vcpkg", type=Path, required=True, help="vcpkg's tree")
    parser.add_argument("--cache", type=Path, required=True, help="directory for the sources")
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("ports", nargs="+", metavar="PORT")
    args = parser.parse_args()
    ports = {port: about(args.vcpkg, port) for port in args.ports}
    failed = fetch_sources([source for port in ports.values() for source in port["sources"]], args.cache)
    result = {}
    for name, port in ports.items():
        text, problems = copyright_text(args.vcpkg, name, args.cache)
        problems = [failed[s["sha512"]] for s in port["sources"] if s["sha512"] in failed] + port["problems"] + problems
        problems += [] if port["license"] else ["no licence"]
        problems += [] if port["sources"] else ["no source"]
        result[name] = {"version": port["version"], "license": port["license"], "free": licence_is_free(port["license"]),
                        "homepage": port["homepage"], "sources": [{"url": s["url"], "sha512": s["sha512"]} for s in port["sources"]], "copyright": text,
                        "problems": list(dict.fromkeys(problems))}
        if result[name]["problems"]:
            print(f"{name}: {'; '.join(result[name]['problems'])}", flush=True)
    args.out.write_text(json.dumps(result, indent=1, sort_keys=True) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
