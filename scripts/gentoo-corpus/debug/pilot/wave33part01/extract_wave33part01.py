"""Prepare private wave 33 part 01 target evidence for review_notices.py."""

import argparse
import gzip
import io
import json
from pathlib import Path
import re
import sys
import tarfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from pilot.part2.extract import DATASET, SOURCE, SOURCE_SUM, check_manifest, index, sha, verified
from pilot.part3.extract_part3 import excerpts, member
from pilot.wave30part1.extract_wave30 import PART, PART_SUM, PUBLIC
from pilot.wave30part3.extract_wave30part3 import COMMENT
from review_notices import decode

TARGETS = decode((HERE / "targets.json").read_bytes())
AUTOTOOLS = (".m4", "Makefile.in")
PREAMBLE = re.compile(rb"\A(?:[ \t]*(?:(?:#|dnl\b)[^\n]*)?\r?\n)+")
TRACKED = AUTOTOOLS + (
    ".c", ".cc", ".c++", ".cpp", ".h", ".h.in", ".hpp", ".m", ".S", ".s", ".asm",
    ".inc", ".tmpl", ".dat", ".tcl", ".style", ".hlp", ".fnt", ".ui", ".qrc", ".rc",
    ".po", ".pl", ".awk", ".list", ".db", ".vxd", ".html",
)
CREDIT = re.compile(rb"copyright|\(c\)\s*(?:19|20)\d\d|\xc2\xa9|@author|authors?\s*:|"
                    rb"(?:written|created|coded|contributed|adapted|modified) by\b", re.I)
TERMS = re.compile(rb"licen[cs]e[ds]?\b|\b[la]?gpl(?:v?\d)?\b|free software|public domain|redistribut|"
                   rb"permission (?:is|to)\b", re.I)


def regular_files(data, row):
    """Never unpack to disk. FAM ships a nested upstream tar and a separate diff."""
    if "inner" in row:
        data = member(data, row["inner"])
        if sha(data) != row["inner_sha256"]:
            raise ValueError("nested tar mismatch")
    if row["file"].endswith(".diff.gz"):
        yield Path(row["file"]).stem, gzip.decompress(data)
        return
    seen = set()
    with tarfile.open(fileobj=io.BytesIO(data)) as archive:
        for entry in archive:
            if entry.isdir():
                continue
            name = entry.name
            if (not entry.isfile() or name in seen or not name.isprintable()
                    or not name.startswith(row["root"] + "/") or ".." in Path(name).parts
                    or Path(name).as_posix() != name):
                raise ValueError(f"unexpected or duplicate member: {name}")
            seen.add(name)
            yield name, archive.extractfile(entry).read()


def banners(data, pattern=COMMENT):
    """Keep adjacent paragraphs and the original line endings, including CRLF."""
    ranges = []
    for block in pattern.finditer(data):
        first = data.count(b"\n", 0, block.start()) + 1
        if first > 40:
            break
        text = block[0].rstrip(b" \n\t\r")
        if CREDIT.search(text) or TERMS.search(text):
            last = first + text.count(b"\n")
            ranges.append(f"{first}-{last}")
    return " ".join(ranges)


def select(info, name, raw, spans, save, track):
    selected = []
    for suffix, part in excerpts(raw, spans):
        key = suffix.removeprefix(".L") or "all"
        info.setdefault("excerpts", {})[key] = save(name + suffix, part)["sha256"]
        selected.append(part)
    if not track:
        return
    if not selected:
        info["gap"] = "no selected notice"
    elif not any(TERMS.search(part) for part in selected):
        info["gap"] = "no terms marker"
    elif not any(CREDIT.search(part) for part in selected):
        info["gap"] = "no credit marker"


def collect(data, row, save):
    members = {}
    explicit = row["members"].copy()
    for name, raw in regular_files(data, row):
        info = members[name] = {"sha256": sha(raw)}
        path = name.removeprefix(row["root"] + "/")
        spans = explicit.pop(path, None)
        if spans is None:
            if path.startswith(tuple(row.get("omit", []))):
                info["gap"] = "outside target scan"
                continue
            if not path.endswith(TRACKED):
                info["gap"] = "inventory only"
                continue
            spans = banners(raw, PREAMBLE if path.endswith(AUTOTOOLS) else COMMENT)
        select(info, name.replace("/", "__"), raw, spans, save, path.endswith(TRACKED))
    if explicit:
        raise ValueError(f"missing members: {sorted(explicit)}")
    inventory = "".join(f"{members[k]['sha256']}  {k}\n" for k in sorted(members))
    if sha(inventory.encode()) != row["inventory_sha256"]:
        raise ValueError(f"member inventory mismatch: {row['file']}")
    return members


def gentoo_inputs(cpv, target, source, sums, save):
    folder = "gentoo/" + re.split(r"-[0-9]", cpv, maxsplit=1)[0]
    recipe = cpv.split("/")[1] + ".ebuild"
    manifest = source(folder + "/Manifest").decode()
    inputs = {"Manifest": {"sha256": sums[folder + "/Manifest"]}}
    expression = target["license"]
    aux = target.get("aux", {}).copy()
    paths = {recipe: "EBUILD", "metadata.xml": "MISC"}
    for name in sorted(p for p in sums if p.startswith(folder + "/files/")):
        paths[name.removeprefix(folder + "/")] = "AUX"
    for path, kind in paths.items():
        data = source(folder + "/" + path)
        check_manifest(manifest, kind, path.removeprefix("files/"), data)
        if kind == "EBUILD" and f'LICENSE="{expression}"' not in data.decode().splitlines():
            raise ValueError(f"LICENSE mismatch: {cpv}")
        inputs[path] = {"sha256": sha(data)}
        if kind in ("EBUILD", "AUX"):
            spans = "1-2" if kind == "EBUILD" else aux.pop(path, "")
            select(inputs[path], "gentoo__" + Path(path).name, data, spans, save, True)
    if aux:
        raise ValueError(f"missing Gentoo files: {sorted(aux)}")
    return manifest, inputs


def build(cache, out, fetch=False):
    release = f"{DATASET}-sources/resolve/{SOURCE}"
    public = f"{DATASET}/resolve/{PUBLIC}/{PART}"
    sums = index(verified(cache, release, "SHA256SUMS", SOURCE_SUM, fetch))
    part = index(verified(cache / PUBLIC, public, "SHA256SUMS", PART_SUM, fetch))
    owners, archives, tree, files = {}, {}, {}, {}

    def source(path):
        return verified(cache, release, path, sums[path], fetch)

    def record(path, data):
        if (not data.strip() or b"\0" in data or len(data) > 16 << 20
                or files.setdefault(path, data) != data):
            raise ValueError(f"invalid or conflicting text: {path}")
        return {"path": "wave33part01/" + path, "sha256": sha(data)}

    for cpv, target in TARGETS.items():
        upstream = {}

        def save(name, data):
            digest = sha(data)
            if digest not in upstream:
                upstream[digest] = record(f"{cpv}/{name}", data)
            return upstream[digest]

        expression = target["license"]
        manifest, tree[cpv] = gentoo_inputs(cpv, target, source, sums, save)
        archives[cpv] = {}
        for row in target["archives"]:
            path = row["file"]
            data = source(path)
            if sums[path] != row["sha256"] or len(data) != row["size"]:
                raise ValueError(f"source index mismatch: {path}")
            check_manifest(manifest, "DIST", Path(path).name, data)
            archives[cpv][path] = {
                "sha256": sha(data), "size": len(data),
                **{k: row[k] for k in ("inner", "inner_sha256", "inventory_sha256") if k in row},
                "members": collect(data, row, save),
            }
        texts = {}
        for token in expression.split() + target.get("additional", []):
            name = f"notices/{token}.txt"
            if name in part:
                text = verified(cache / PUBLIC, public, name, part[name], fetch)
                if sha(text) != sums["gentoo/licenses/" + token]:
                    raise ValueError(f"pilot text mismatch: {token}")
            else:
                name = "gentoo/licenses/" + token
                text = source(name)
            texts[token] = record(name, text)
        owners[cpv] = {"license": expression, "upstream": list(upstream.values()),
                       "texts": texts, "exceptions": target["review"]}

    out.mkdir(parents=True)
    for name, data in files.items():
        dest = out / "sources" / "wave33part01" / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
    evidence = {
        "owners": owners, "packages": {}, "archives": archives, "gentoo": tree,
        "source_revision": SOURCE, "public_revision": PUBLIC, "part": PART,
    }
    (out / "evidence.json").write_bytes((json.dumps(evidence, indent=2) + "\n").encode())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch", action="store_true", help="fetch missing verified inputs")
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    build(args.cache, args.out, args.fetch)
