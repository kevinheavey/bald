"""Prepare private target-only evidence for Wave 32 part 04."""

import argparse
import io
import json
from pathlib import Path
import re
import sys
import tarfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from part2.extract import DATASET, SOURCE, SOURCE_SUM, check_manifest, excerpt, index, sha, verified

PUBLIC = "74401795299e7be1654b8dd0f72a8b41ab0f639e"
PART = "gentoo-debug/recovery-20261230/w001/part-01"
PART_SUM = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"
TARGETS = json.loads(Path(__file__).with_name("targets.json").read_bytes())
CODE = (".c", ".h", ".l", ".y")
TERMS = re.compile(rb"\bGPL|General Public Licen[cs]e|Permission (?:is hereby granted|to use)|Redistribution and use", re.I)


def inventory(archive, target):
    prefix = target["root"] + "/"
    selected = {spec.partition(":")[0] for spec in target["members"]}
    hashes = {}
    for member in archive:
        name = member.name.removeprefix(prefix)
        if name not in selected and not name.endswith(CODE):
            continue
        if (not member.name.startswith(prefix) or not member.isfile() or name in hashes
                or Path(name).is_absolute() or ".." in Path(name).parts):
            raise ValueError(f"unexpected member: {member.name}")
        hashes[name] = sha(archive.extractfile(member).read())
    rows = "".join(f"{digest}  {name}\n" for name, digest in sorted(hashes.items()))
    if selected - hashes.keys() or sha(rows.encode()) != target["inventory_sha256"]:
        raise ValueError(f"member inventory mismatch: {prefix}")
    return hashes


def build(cache, out, fetch=False):
    release = f"{DATASET}-sources/resolve/{SOURCE}"
    public = f"{DATASET}/resolve/{PUBLIC}/{PART}"
    sums = index(verified(cache, release, "SHA256SUMS", SOURCE_SUM, fetch))
    part = index(verified(cache / "part", public, "SHA256SUMS", PART_SUM, fetch))
    owners, archives, files = {}, {}, {}

    def source(name):
        return verified(cache, release, name, sums[name], fetch)

    def record(name, data):
        path = "wave32part04/" + name
        if files.setdefault(path, data) != data:
            raise ValueError(f"conflicting evidence: {path}")
        return {"path": path, "sha256": sha(data)}

    for cpv, target in TARGETS.items():
        folder = "gentoo/" + re.split(r"-\d", cpv, 1)[0]
        recipe = cpv.split("/")[1] + ".ebuild"
        manifest = source(f"{folder}/Manifest").decode()
        ebuild = source(f"{folder}/{recipe}")
        check_manifest(manifest, "EBUILD", recipe, ebuild)
        expression = target["license"]
        if f'LICENSE="{expression}"'.encode() not in ebuild.splitlines():
            raise ValueError(f"LICENSE mismatch: {cpv}")
        path = target["file"]
        data = source(path)
        if len(data) != target["size"] or sums[path] != target["sha256"]:
            raise ValueError(f"source index mismatch: {path}")
        check_manifest(manifest, "DIST", Path(path).name, data)

        upstream = []
        selected, terms = set(), set()
        with tarfile.open(fileobj=io.BytesIO(data)) as archive:
            hashes = inventory(archive, target)
            for spec in target["members"]:
                name, raw = excerpt(archive, target["root"], spec)
                upstream.append(record(name, raw))
                member = spec.partition(":")[0]
                selected.add(member)
                if TERMS.search(raw):
                    terms.add(member)
        code = {name for name in hashes if name.endswith(CODE)}
        archives[cpv] = {
            "path": path, "sha256": sums[path], "size": len(data),
            "member_sha256": hashes,
            "no_excerpt": sorted(code - selected),
            "no_terms_marker_in_excerpt": sorted((selected & code) - terms),
        }
        token = expression.removesuffix("+")
        notice = f"notices/{token}.txt"
        generic = verified(cache / "part", public, notice, part[notice], fetch)
        texts = {token: record(notice, generic)}
        if cpv == "app-text/bogosort-0.4.2-r1":
            texts["LGPL-2"] = record("notices/LGPL-2.txt", source("gentoo/licenses/LGPL-2"))
        owners[cpv] = {
            "license": expression, "texts": texts,
            "upstream": upstream, "exceptions": [target["review"]],
        }

    out.mkdir(parents=True)
    for name, data in files.items():
        dest = out / "sources" / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
    result = {
        "packages": {}, "owners": owners, "archives": archives,
        "source_revision": SOURCE, "public_revision": PUBLIC, "part": PART,
    }
    (out / "evidence.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--fetch", action="store_true", help="download missing inputs")
    args = parser.parse_args()
    build(args.cache, args.out, args.fetch)
