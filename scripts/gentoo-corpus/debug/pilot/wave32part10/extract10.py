"""Extract private target evidence for Gentoo32 Attribution10."""

import argparse
import io
import json
from pathlib import Path
import re
import sys
import tarfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from pilot.part2.extract import (
    DATASET, SOURCE, SOURCE_SUM, check_manifest, excerpt, index, sha, verified,
)

PUBLIC = "74401795299e7be1654b8dd0f72a8b41ab0f639e"
PART = "gentoo-debug/recovery-20261230/w001/part-01"
PART_SUM = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"
TARGETS = json.loads(Path(__file__).with_name("targets.json").read_bytes())
CODE = {".c", ".cpp", ".h", ".h1", ".h2", ".l", ".y", ".s", ".lua"}


def inventory(archive, target):
    prefix = target["root"] + "/"
    hashes = {}
    for member in archive:
        if not member.isfile() or not member.name.startswith(prefix):
            continue
        name = member.name[len(prefix):]
        if not name.startswith(target["scope"]) and name != "AUTHORS":
            continue
        if name in hashes:
            raise ValueError(f"duplicate member: {name}")
        hashes[name] = sha(archive.extractfile(member).read())
    if sha(json.dumps(hashes, sort_keys=True).encode()) != target["members_sha256"]:
        raise ValueError(f"member mismatch: {prefix}")
    return hashes


def gaps(hashes, selected):
    """Flag missing excerpt markers, never infer a grant from package metadata."""
    result = {}
    for name in hashes:
        if Path(name).suffix not in CODE:
            continue
        data = selected.get(name, b"")
        missing = []
        if not re.search(rb"copyright|\(c\) [12][90]|author:|@author|written by", data, re.I):
            missing.append("attribution")
        if not re.search(rb"public licen[cs]e|\bGPL\b|public domain|permission for free|redistribution and use", data, re.I):
            missing.append("terms")
        if missing:
            result[name] = missing
    return result


def build(cache, out, fetch=False):
    release = f"{DATASET}-sources/resolve/{SOURCE}"
    public = f"{DATASET}/resolve/{PUBLIC}/{PART}"
    sums = index(verified(cache, release, "SHA256SUMS", SOURCE_SUM, fetch))
    part = index(verified(cache / "part", public, "SHA256SUMS", PART_SUM, fetch))
    owners, archives, files = {}, {}, {}

    def source(path):
        return verified(cache, release, path, sums[path], fetch)

    def record(name, data):
        path = "wave32part10/" + name
        files[path] = data
        return {"path": path, "sha256": sha(data)}

    for cpv, target in TARGETS.items():
        category, pf = cpv.split("/")
        folder = f"gentoo/{category}/{pf.split('-')[0]}"
        recipe = pf + ".ebuild"
        manifest = source(f"{folder}/Manifest").decode()
        ebuild = source(f"{folder}/{recipe}")
        check_manifest(manifest, "EBUILD", recipe, ebuild)
        expression = target["license"]
        if f'LICENSE="{expression}"' not in ebuild.decode().splitlines():
            raise ValueError(f"LICENSE mismatch: {cpv}")
        path = target["archive"]
        if sums[path] != target["sha256"]:
            raise ValueError(f"release mismatch: {path}")
        data = source(path)
        check_manifest(manifest, "DIST", Path(path).name, data)
        patches = {}
        for name in sums:
            if name.startswith(folder + "/files/") and name.endswith(".patch"):
                check_manifest(manifest, "AUX", Path(name).name, source(name))
                patches[name] = sums[name]
        upstream, selected = [], {}
        with tarfile.open(fileobj=io.BytesIO(data)) as archive:
            hashes = inventory(archive, target)
            for span, names in target["ranges"].items():
                for name in names:
                    spec = name if span == "all" else f"{name}:{span}"
                    label, content = excerpt(archive, target["root"], spec)
                    if name not in hashes:
                        raise ValueError(f"outside inventory: {name}")
                    selected[name] = selected.get(name, b"") + content
                    upstream.append(record(label, content))
        archives[cpv] = {
            "path": path, "sha256": sums[path], "size": len(data),
            "ebuild_sha256": sha(ebuild), "patches": patches,
            "root": target["root"], "members": hashes, "gaps": gaps(hashes, selected),
        }
        token = expression.removesuffix("+")
        name = f"notices/{token}.txt"
        text = verified(cache / "part", public, name, part[name], fetch)
        owners[cpv] = {
            "license": expression, "upstream": upstream,
            "texts": {token: record(name, text)}, "exceptions": [target["review"]],
        }

    out.mkdir(parents=True)
    for name, data in files.items():
        path = out / "sources" / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    result = {
        "source_revision": SOURCE, "public_revision": PUBLIC, "part": PART,
        "owners": owners, "archives": archives,
    }
    (out / "evidence.json").write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--fetch", action="store_true")
    args = parser.parse_args()
    build(args.cache, args.out, args.fetch)
