"""Extract private target evidence for wave 32 part 03."""

import argparse
import io
import json
from pathlib import Path
import re
import sys
import tarfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent.parent))
from pilot.part2.extract import (
    DATASET, SOURCE, SOURCE_SUM, check_manifest, excerpt, index, sha, verified,
)

PUBLIC = "74401795299e7be1654b8dd0f72a8b41ab0f639e"
PART = "gentoo-debug/recovery-20261230/w001/part-01"
PART_SUM = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"
KERNEL = "https://raw.githubusercontent.com/torvalds/linux/830b3c68c1fb1e9176028d02ef86f3cf76aa2476/LICENSES/exceptions"
NOTE_SUM = "8e378ab93586eb55135d3bc119cce787f7324f48394777d00c34fa3d0be3303f"
TARGETS = json.loads((HERE / "targets.json").read_bytes())


def selections(archive, target):
    root = target["root"]
    spans = {}
    for span, names in target["ranges"].items():
        for name in names.split():
            spans.setdefault(name, []).append(span)
    hashes = {}
    for member in archive:
        name = member.name.removeprefix(root + "/")
        if name not in spans and not name.endswith((".c", ".h", ".l", ".y")):
            continue
        if name in hashes or not member.isfile():
            raise ValueError(f"duplicate or nonregular member: {name}")
        hashes[name] = sha(archive.extractfile(member).read())
    if sha(json.dumps(hashes, sort_keys=True).encode()) != target["members_sha256"]:
        raise ValueError(f"member digest mismatch: {root}")
    inventory = {
        name: {"sha256": digest, "ranges": spans.get(name, [])}
        for name, digest in sorted(hashes.items())
    }
    pieces = []
    for name, ranges in spans.items():
        for span in ranges:
            spec = name if span == "all" else f"{name}:{span}"
            pieces.append(excerpt(archive, root, spec))
    return inventory, pieces


def build(cache, out, fetch=False):
    release = f"{DATASET}-sources/resolve/{SOURCE}"
    public = f"{DATASET}/resolve/{PUBLIC}/{PART}"
    sums = index(verified(cache, release, "SHA256SUMS", SOURCE_SUM, fetch))
    part = index(verified(cache / "part", public, "SHA256SUMS", PART_SUM, fetch))
    files = {}
    owners = {}
    archives = {}

    def source(path):
        return verified(cache, release, path, sums[path], fetch)

    def record(path, data):
        files[path] = data
        return {"path": f"wave32part03/{path}", "sha256": sha(data)}

    def text(token):
        name = f"notices/{token}.txt"
        if name in part:
            data = verified(cache / "part", public, name, part[name], fetch)
        elif token == "Linux-syscall-note":
            data = verified(cache, KERNEL, token, NOTE_SUM, fetch)
        else:
            data = source("gentoo/licenses/" + token)
        return record(name, data)

    for target in TARGETS:
        cpv = target["cpv"]
        folder = "gentoo/" + re.split(r"-\d", cpv, maxsplit=1)[0]
        recipe = cpv.split("/")[1] + ".ebuild"
        manifest = source(f"{folder}/Manifest").decode()
        ebuild = source(f"{folder}/{recipe}")
        check_manifest(manifest, "EBUILD", recipe, ebuild)
        expression = target["license"]
        if f'LICENSE="{expression}"' not in ebuild.decode().splitlines():
            raise ValueError(f"LICENSE mismatch: {cpv}")
        patches = {}
        for path in sorted(sums):
            if path.startswith(folder + "/files/") and path.endswith(".patch"):
                patch = source(path)
                check_manifest(manifest, "AUX", Path(path).name, patch)
                patches[path] = sums[path]
        path = target["file"]
        data = source(path)
        if sums[path] != target["sha256"] or len(data) != target["size"]:
            raise ValueError(f"source index mismatch: {cpv}")
        check_manifest(manifest, "DIST", Path(path).name, data)
        with tarfile.open(fileobj=io.BytesIO(data)) as archive:
            inventory, pieces = selections(archive, target)
        archives[cpv] = {
            "path": path, "sha256": sums[path], "size": len(data),
            "ebuild_sha256": sha(ebuild), "patches": patches,
            "root": target["root"], "members": inventory,
        }
        tokens = [t.removesuffix("+") for t in expression.split()]
        owners[cpv] = {
            "license": expression,
            "upstream": [record(name, content) for name, content in pieces],
            "texts": {t: text(t) for t in tokens + target["additional"]},
            "exceptions": [target["review"]],
        }

    out.mkdir(mode=0o700, parents=True)
    for name, data in files.items():
        path = out / "sources" / "wave32part03" / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    result = {
        "owners": owners, "archives": archives, "source_revision": SOURCE,
        "public_revision": PUBLIC, "part": PART, "kernel_exceptions": KERNEL,
    }
    (out / "evidence.json").write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--fetch", action="store_true")
    args = parser.parse_args()
    build(args.cache, args.out, args.fetch)
