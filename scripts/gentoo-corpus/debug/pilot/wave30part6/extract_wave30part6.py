"""Prepare private target notices and archive provenance for wave 30 part 6."""

import argparse
import io
import json
from pathlib import Path
import re
import sys
import tarfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from part2 import extract as pilot

PUBLIC = "74401795299e7be1654b8dd0f72a8b41ab0f639e"
PART = "gentoo-debug/recovery-20261230/w001/part-01"
PART_SUM = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"
TARGETS = json.loads((HERE / "targets.json").read_bytes())


def selections(data, target, record):
    upstream = {}
    provenance = {}
    with tarfile.open(fileobj=io.BytesIO(data)) as archive:
        names = archive.getnames()
        for ranges, paths in target["members"].items():
            for path in paths:
                name = f"{target['root']}/{path}"
                if names.count(name) != 1 or name in provenance:
                    raise ValueError(f"missing or duplicate member: {name}")
                _, raw = pilot.excerpt(archive, target["root"], path)
                fragments = {}
                for span in ranges.split():
                    spec = path if span == "all" else f"{path}:{span}"
                    output, content = pilot.excerpt(archive, target["root"], spec)
                    digest = pilot.sha(content)
                    if digest not in upstream:
                        upstream[digest] = record(output, content)
                    fragments[span] = digest
                provenance[name] = {"sha256": pilot.sha(raw), "excerpts": fragments}
    return list(upstream.values()), provenance


def build(cache, out, fetch=False):
    release = f"{pilot.DATASET}-sources/resolve/{pilot.SOURCE}"
    public = f"{pilot.DATASET}/resolve/{PUBLIC}/{PART}"
    sums = pilot.index(pilot.verified(cache, release, "SHA256SUMS", pilot.SOURCE_SUM, fetch))
    part = pilot.index(pilot.verified(cache / "part", public, "SHA256SUMS", PART_SUM, fetch))
    files = {}
    owners = {}
    archives = {}

    def source(path):
        return pilot.verified(cache, release, path, sums[path], fetch)

    def record(path, data):
        if files.setdefault(path, data) != data:
            raise ValueError(f"conflicting excerpt: {path}")
        return {"path": f"wave30part6/{path}", "sha256": pilot.sha(data)}

    for cpv, target in TARGETS.items():
        folder = "gentoo/" + re.split(r"-[0-9]", cpv, maxsplit=1)[0]
        recipe = cpv.split("/")[1] + ".ebuild"
        manifest = source(f"{folder}/Manifest").decode()
        ebuild = source(f"{folder}/{recipe}")
        pilot.check_manifest(manifest, "EBUILD", recipe, ebuild)
        expression = target["license"]
        if f'LICENSE="{expression}"' not in ebuild.decode().splitlines():
            raise ValueError(f"LICENSE mismatch: {cpv}")
        path = target["file"]
        data = source(path)
        if sums[path] != target["sha256"] or len(data) != target["size"]:
            raise ValueError(f"source index mismatch: {path}")
        pilot.check_manifest(manifest, "DIST", Path(path).name, data)
        upstream, members = selections(data, target, record)
        archives[cpv] = {
            "path": path, "size": len(data), "sha256": sums[path],
            "ebuild": f"{folder}/{recipe}", "members": members,
        }
        texts = {}
        for token in expression.split():
            if token in {"||", "(", ")"}:
                continue
            key = token.removesuffix("+")
            name = f"notices/{key}.txt"
            if name in part:
                text = pilot.verified(cache / "part", public, name, part[name], fetch)
            else:
                name = f"gentoo/licenses/{key}"
                text = source(name)
            texts[key] = record(name, text)
        owners[cpv] = {
            "license": expression, "texts": texts, "upstream": upstream,
            "exceptions": [target["review"]],
        }

    out.mkdir(parents=True)
    for path, data in files.items():
        dest = out / "sources" / "wave30part6" / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
    evidence = {
        "owners": owners, "packages": {}, "archives": archives,
        "source_revision": pilot.SOURCE, "public_revision": PUBLIC, "part": PART,
    }
    (out / "evidence.json").write_bytes((json.dumps(evidence, indent=2) + "\n").encode())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--fetch", action="store_true")
    args = parser.parse_args()
    build(args.cache, args.out, args.fetch)
