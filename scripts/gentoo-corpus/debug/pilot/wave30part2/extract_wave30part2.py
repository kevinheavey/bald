"""Build a private target-only notice draft for wave 30, part 2."""

import argparse
import bz2
import gzip
from fnmatch import fnmatchcase
import io
import json
from pathlib import Path
import sys
import tarfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from part2 import extract as pilot

PUBLIC = "74401795299e7be1654b8dd0f72a8b41ab0f639e"
PART = "gentoo-debug/recovery-20261230/w001/part-01"
PART_SUM = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"
TARGETS = json.loads(Path(__file__).with_name("targets.json").read_bytes())


def selections(archive, row):
    root = row["root"]
    entries = {}
    for member in archive:
        if member.name.startswith(root + "/"):
            name = member.name[len(root) + 1:]
            if name in entries:
                raise ValueError(f"duplicate member: {name}")
            entries[name] = member
    for spec in row["members"]:
        pattern, _, span = spec.partition(":")
        matches = sorted(name for name in entries if fnmatchcase(name, pattern))
        if not matches:
            raise ValueError(f"missing member: {spec}")
        for name in matches:
            item = entries[name]
            if not item.isfile() or ".." in Path(name).parts or name.startswith("/"):
                raise ValueError(f"unsafe member: {name}")
            path, data = pilot.excerpt(archive, root, name + ":" + span)
            yield path, data, {
                "member": item.name,
                "lines": span or "all",
                "member_sha256": pilot.sha(archive.extractfile(item).read()),
            }


def build(cache, out, fetch=False):
    release = f"{pilot.DATASET}-sources/resolve/{pilot.SOURCE}"
    public = f"{pilot.DATASET}/resolve/{PUBLIC}/{PART}"
    sums = pilot.index(pilot.verified(cache, release, "SHA256SUMS", pilot.SOURCE_SUM, fetch))
    part = pilot.index(pilot.verified(cache / "part", public, "SHA256SUMS", PART_SUM, fetch))

    def source(name):
        return pilot.verified(cache, release, name, sums[name], fetch)

    def save(name, data):
        path = Path("wave30part2") / name
        dest = out / "sources" / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        with dest.open("xb") as stream:
            stream.write(data)
        return {"path": path.as_posix(), "sha256": pilot.sha(data)}

    out.mkdir(parents=True)
    owners, archives, generic = {}, {}, {}
    for row in TARGETS:
        cpv, name, license_expr = row["cpv"], row["file"], row["license"]
        category, pf = cpv.split("/")
        folder = f"gentoo/{category}/{pf.split('-')[0]}"
        manifest = source(folder + "/Manifest").decode()
        recipe = pf + ".ebuild"
        ebuild = source(f"{folder}/{recipe}")
        pilot.check_manifest(manifest, "EBUILD", recipe, ebuild)
        if f'LICENSE="{license_expr}"' not in ebuild.decode().splitlines():
            raise ValueError(f"LICENSE mismatch: {cpv}")
        inputs = [f"{folder}/Manifest", f"{folder}/{recipe}"]
        for patch in row.get("patches", []):
            inputs.append(f"{folder}/files/{patch}")
            pilot.check_manifest(manifest, "AUX", patch, source(inputs[-1]))
        data = source(name)
        if sums[name] != row["sha256"] or len(data) != row["size"]:
            raise ValueError(f"archive mismatch: {name}")
        pilot.check_manifest(manifest, "DIST", Path(name).name, data)
        members, unique = [], {}
        # Random member reads would repeatedly decompress the same pinned archive.
        unpack = bz2.decompress if name.endswith(".bz2") else gzip.decompress
        with tarfile.open(fileobj=io.BytesIO(unpack(data)), mode="r:") as archive:
            for path, content, origin in selections(archive, row):
                if content not in unique:
                    unique[content] = save(path, content)
                members.append({**origin, **unique[content]})
        archives[cpv] = {
            "path": name, "size": len(data), "sha256": sums[name],
            "gentoo": {key: sums[key] for key in inputs}, "members": members,
        }
        texts = {}
        for token in license_expr.split() + row["additional"]:
            if token in {"||", "(", ")"}:
                continue
            key = token.removesuffix("+")
            if key not in generic:
                path = f"gentoo/licenses/{key}"
                notice = f"notices/{key}.txt"
                if notice in part and part[notice] != sums[path]:
                    raise ValueError(f"public notice mismatch: {key}")
                generic[key] = save(path, source(path))
            texts[key] = generic[key]
        owners[cpv] = {
            "license": license_expr, "upstream": list(unique.values()),
            "texts": texts, "exceptions": [row["review"]],
        }
    evidence = {
        "owners": owners, "packages": {}, "archives": archives,
        "source_revision": pilot.SOURCE, "public_revision": PUBLIC, "part": PART,
    }
    (out / "evidence.json").write_text(json.dumps(evidence, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch", action="store_true")
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    build(args.cache, args.out, args.fetch)
