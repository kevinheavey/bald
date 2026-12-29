"""Extract private target attribution for the eleven wave 30 part 1 rebuilds."""

import argparse
import io
import json
from pathlib import Path
import re
import sys
import tarfile
import zipfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from pilot.part2.extract import DATASET, SOURCE, SOURCE_SUM, check_manifest, index, sha, verified
from pilot.part3.extract_part3 import excerpts

PUBLIC = "74401795299e7be1654b8dd0f72a8b41ab0f639e"
PART = "gentoo-debug/recovery-20261230/w001/part-01"
PART_SUM = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"
TARGETS = json.loads(Path(__file__).with_name("targets.json").read_bytes())


def regular_files(data):
    """Read by identity, never unpack archive paths onto disk."""
    stream = io.BytesIO(data)
    if zipfile.is_zipfile(stream):
        with zipfile.ZipFile(stream) as archive:
            for item in archive.infolist():
                if not item.is_dir() and (item.external_attr >> 28) in (0, 8):
                    yield item.filename, archive.read(item)
    else:
        stream.seek(0)
        with tarfile.open(fileobj=stream) as archive:
            for item in archive:
                if item.isfile():
                    yield item.name, archive.extractfile(item).read()


def selections(row, members):
    # Retain generated-file banners preceding the grant, including Unicode tables.
    explicit = {s.split(":")[0] for s in row["members"] if ":1-" in s}
    for spec in row["members"]:
        name, _, span = spec.partition(":")
        yield name, span or "all"
    for name, data in sorted(members.items()):
        if name in explicit or not name.endswith((".c", ".h", ".h.in", ".S")):
            continue
        for match in re.finditer(rb"/\*.*?\*/", data, re.S):
            if data[:match.start()].count(b"\n") > 4:
                break
            if re.search(rb"copyright|public domain|license|\xc2\xa9|free software|redistribution",
                         match[0], re.I):
                yield name, "1-" + str(data[:match.end()].count(b"\n") + 1)
                break


def build(cache, out, fetch=False):
    release = f"{DATASET}-sources/resolve/{SOURCE}"
    public = f"{DATASET}/resolve/{PUBLIC}/{PART}"
    sums = index(verified(cache, release, "SHA256SUMS", SOURCE_SUM, fetch))
    part = index(verified(cache / PUBLIC, public, "SHA256SUMS", PART_SUM, fetch))
    draft = {"owners": {}, "packages": {}}
    provenance = {"source": SOURCE, "public": PUBLIC, "part": PART, "archives": {}}
    files = {}

    def source(path):
        return verified(cache, release, path, sums[path], fetch)

    def record(path, data):
        path = "wave30part1/" + path
        if ".." in Path(path).parts or files.setdefault(path, data) != data:
            raise ValueError(f"invalid or conflicting output: {path}")
        return {"path": path, "sha256": sha(data)}

    for row in TARGETS:
        cpv = row["cpv"]
        pf = cpv.split("/")[1]
        folder = "gentoo/" + re.sub(r"-[0-9.]+(-r\d+)?$", "", cpv)
        recipe = f"{folder}/{pf}.ebuild"
        manifest = source(folder + "/Manifest").decode()
        ebuild = source(recipe)
        check_manifest(manifest, "EBUILD", pf + ".ebuild", ebuild)
        expression = row["license"]
        if f'LICENSE="{expression}"' not in ebuild.decode().splitlines():
            raise ValueError(f"unexpected LICENSE for {cpv}")
        path = row["file"]
        if sums[path] != row["sha256"]:
            raise ValueError(f"release mismatch: {path}")
        data = source(path)
        if len(data) != row["size"]:
            raise ValueError(f"size mismatch: {path}")
        check_manifest(manifest, "DIST", Path(path).name, data)
        tree = {recipe: sums[recipe], folder + "/Manifest": sums[folder + "/Manifest"]}
        for aux in sorted(p for p in sums if p.startswith(folder + "/files/")):
            check_manifest(manifest, "AUX", aux.split("/files/")[1], source(aux))
            tree[aux] = sums[aux]

        prefix = row["root"] + "/" if row["root"] else ""
        members = {}
        for full, content in regular_files(data):
            name = full.removeprefix(prefix)
            if not full.startswith(prefix) or name in members:
                raise ValueError(f"unexpected or duplicate member: {full}")
            members[name] = content
        origins = []
        provenance["archives"][cpv] = {
            "path": path, "sha256": sums[path], "tree": tree, "notices": origins,
            "members": {prefix + k: sha(v) for k, v in sorted(members.items())},
        }
        unique = {}
        for name, span in selections(row, members):
            for suffix, content in excerpts(members[name], span):
                digest = sha(content)
                if digest not in unique:
                    unique[digest] = record(f"{cpv}/{prefix}{name}{suffix}", content)
                origins.append({"member": prefix + name, "lines": span, **unique[digest]})
        texts = {}
        for token in expression.split() + row["extra"]:
            if token in {"||", "(", ")"}:
                continue
            key = token.removesuffix("+")
            name = f"notices/{key}.txt"
            if name in part:
                text = verified(cache / PUBLIC, public, name, part[name], fetch)
            else:
                name = "gentoo/licenses/" + key
                text = source(name)
            texts[key] = record(name, text)
        draft["owners"][cpv] = {
            "license": expression, "upstream": list(unique.values()),
            "texts": texts, "exceptions": [row["review"]],
        }

    out.mkdir(parents=True)
    for name, data in files.items():
        dest = out / "sources" / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
    for name, obj in (("owners", draft), ("provenance", provenance)):
        (out / (name + ".json")).write_bytes((json.dumps(obj, indent=2) + "\n").encode())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--fetch", action="store_true", help="fetch missing verified inputs")
    args = parser.parse_args()
    build(args.cache, args.out, args.fetch)
