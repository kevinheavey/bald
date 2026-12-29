"""Prepare private, unapproved target notice evidence for wave 33 part 02."""

import argparse
import bz2
import io
import json
from pathlib import Path
import re
import sys
import tarfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from pilot.part2.extract import DATASET, SOURCE, SOURCE_SUM, check_manifest, index, sha, verified
from pilot.part3.extract_part3 import excerpts
from review_notices import decode

PUBLIC = "74401795299e7be1654b8dd0f72a8b41ab0f639e"
PART = "gentoo-debug/recovery-20261230/w001/part-01"
PART_SUM = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"
TARGETS = decode((HERE / "targets.json").read_bytes())
CODE = (
    ".c", ".h", ".cc", ".cpp", ".cxx", ".hh", ".hpp", ".c.in", ".h.in", ".cpp.in",
    ".cin", ".hin", ".l", ".y", ".flex", ".bison", ".i", ".xpm",
)


def members(spec, data):
    """Only regular files, keyed by original name. Never unpack onto disk."""
    if spec["file"].endswith(".patch.bz2"):
        return {Path(spec["file"]).stem: bz2.decompress(data)}
    result = {}
    with tarfile.open(fileobj=io.BytesIO(data)) as archive:
        for entry in archive:
            if entry.isdir():
                continue
            name = entry.name
            if (
                not entry.isfile() or not name.startswith(spec["root"] + "/")
                or ".." in Path(name).parts or name in result
            ):
                raise ValueError(f"unexpected or duplicate member: {name}")
            result[name] = archive.extractfile(entry).read()
    return result


def selections(groups, prefix, files, upstream, record):
    """Keep every origin even when several members have the same notice."""
    selected = {}
    for ranges, paths in groups.items():
        for path in paths:
            name = prefix + path
            if name not in files or name in selected or not ranges.strip():
                raise ValueError(f"missing or duplicate selection: {name}")
            selected[name] = {}
            for suffix, data in excerpts(files[name], ranges):
                span = suffix.removeprefix(".L") or "all"
                if span in selected[name]:
                    raise ValueError(f"duplicate range for {name}: {span}")
                digest = sha(data)
                if digest not in upstream:
                    # review_notices prints only the basename. Retain the archive context.
                    upstream[digest] = record(name.replace("/", "__") + suffix, data)
                selected[name][span] = digest
    return selected


def build(cache, out, fetch=False):
    release = f"{DATASET}-sources/resolve/{SOURCE}"
    public = f"{DATASET}/resolve/{PUBLIC}/{PART}"
    sums = index(verified(cache / "source", release, "SHA256SUMS", SOURCE_SUM, fetch))
    part = index(verified(cache / "pilot", public, "SHA256SUMS", PART_SUM, fetch))
    owners, files = {}, {}

    def source(path):
        return verified(cache / "source", release, path, sums[path], fetch)

    def save(path, data):
        if (
            not data.strip() or b"\0" in data or Path(path).is_absolute()
            or ".." in Path(path).parts or files.setdefault(path, data) != data
        ):
            raise ValueError(f"invalid or conflicting evidence: {path}")
        return {"path": "wave33part02/" + path, "sha256": sha(data)}

    # Cache the release rows for independent replay with PyArrow in the focused test.
    provenance = {
        "source": SOURCE, "source_sum": SOURCE_SUM, "public": PUBLIC,
        "part": PART, "part_sum": PART_SUM, "targets": {},
        "indexes": {p: sha(source(p)) for p in ("sources.parquet", "configurations.parquet")},
    }
    for cpv, target in TARGETS.items():
        folder = "gentoo/" + re.split(r"-[0-9]", cpv, maxsplit=1)[0]
        recipe = cpv.split("/")[1] + ".ebuild"
        manifest = source(folder + "/Manifest").decode()
        ebuild = source(f"{folder}/{recipe}")
        check_manifest(manifest, "EBUILD", recipe, ebuild)
        expression = target["license"]
        if f'LICENSE="{expression}"' not in ebuild.decode().splitlines():
            raise ValueError(f"LICENSE mismatch: {cpv}")
        tree = {folder + "/" + p: sums[folder + "/" + p] for p in ("Manifest", recipe)}
        aux = {}
        for name in sorted(p for p in sums if p.startswith(folder + "/files/")):
            aux[name] = source(name)
            check_manifest(manifest, "AUX", name.split("/files/")[1], aux[name])
            tree[name] = sums[name]

        def record(path, data):
            return save(f"{cpv}/{path}", data)

        upstream, archives = {}, {}
        for spec in target["archives"]:
            path = spec["file"]
            data = source(path)
            if path in archives or sums[path] != spec["sha256"] or len(data) != spec["size"]:
                raise ValueError(f"source index mismatch: {path}")
            check_manifest(manifest, "DIST", Path(path).name, data)
            raw = members(spec, data)
            hashes = {k: sha(v) for k, v in sorted(raw.items())}
            if sha(json.dumps(hashes, separators=(",", ":")).encode()) != spec["members_sha256"]:
                raise ValueError(f"member inventory mismatch: {path}")
            prefix = spec["root"] + "/" if "root" in spec else ""
            selected = selections(spec["members"], prefix, raw, upstream, record)
            archives[path] = {
                "sha256": sums[path], "size": len(data), "members": hashes, "excerpts": selected,
                "unselected_code": [n for n in hashes if n.endswith(CODE) and n not in selected],
            }

        provenance["targets"][cpv] = {
            "archives": archives, "tree": tree,
            "aux": selections(target.get("aux", {}), folder + "/files/", aux, upstream, record),
        }
        texts = {}
        for token in expression.split() + target["extra"]:
            if token in {"||", "(", ")"}:
                continue
            key = token.removesuffix("+")
            name = f"notices/{key}.txt"
            if name in part:
                text = verified(cache / "pilot", public, name, part[name], fetch)
            else:
                name = "gentoo/licenses/" + key
                text = source(name)
            texts[key] = save(name, text)
        owners[cpv] = {
            "license": expression, "upstream": list(upstream.values()),
            "texts": texts, "exceptions": target["exceptions"],
        }

    out.mkdir(mode=0o700, parents=True)
    for name, data in files.items():
        dest = out / "sources" / "wave33part02" / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
    for name, obj in (("owners", {"owners": owners, "packages": {}}), ("provenance", provenance)):
        (out / (name + ".json")).write_bytes((json.dumps(obj, indent=2) + "\n").encode())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--fetch", action="store_true", help="fetch missing pinned inputs")
    args = parser.parse_args()
    build(args.cache, args.out, args.fetch)
