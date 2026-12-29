"""Extract private Wave 32 target evidence from the pinned sources cache."""

import argparse
import json
from pathlib import Path
import sys
import tarfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from pilot.part2.extract import check_manifest, sha
from pilot.part3.extract_part3 import excerpts
from sources import Release

TARGETS = json.loads(Path(__file__).with_name("targets.json").read_bytes())


def selections(archive, target):
    """Bind every selected path and complete member digest before slicing."""
    root = target["root"] + "/"
    members = {}
    for entry in archive:
        if entry.name.startswith(root):
            name = entry.name[len(root):]
            if name in members:
                raise ValueError(f"duplicate member {name}")
            members[name] = entry

    spans = {}
    contents = {}
    for ranges, names in target["ranges"].items():
        for name in names.split():
            entry = members.get(name)
            if name in spans or not entry or not entry.isfile():
                raise ValueError(f"expected one regular member {name}")
            spans[name] = ranges
    # Read in archive order to avoid repeated decompression of bzip2 streams.
    for name, entry in members.items():
        if name in spans:
            contents[name] = archive.extractfile(entry).read()
    hashes = {name: sha(data) for name, data in contents.items()}
    if sha(json.dumps(hashes, sort_keys=True).encode()) != target["members_sha256"]:
        raise ValueError("member hash mismatch")

    unselected = sorted(
        name for name, entry in members.items()
        if entry.isfile() and name not in spans
        and name.endswith((".c", ".cc", ".cpp", ".h", ".h.in", ".lex"))
    )
    return hashes, spans, contents, unselected


def prepare(cache, out, fetch=False):
    release = Release(cache, offline=not fetch)
    out.mkdir(parents=True)
    root = out / "sources" / "wave32part01"
    owners, audit = {}, {}

    def save(name, data):
        path = root / name
        path.resolve().relative_to(root.resolve())
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        return {"path": "wave32part01/" + name, "sha256": sha(data)}

    for cpv, target in TARGETS.items():
        config, = release.configs[cpv]
        name, = config["files"]
        row = release.sources[cpv, name]
        license = target["license"]
        if row["license"] != license or row["sha256"] != target["sha256"]:
            raise ValueError(f"unexpected source row for {cpv}")
        ebuild = release.get(config["ebuild"], config["ebuild_sha256"])
        if f'LICENSE="{license}"' not in ebuild.read_text().splitlines():
            raise ValueError(f"unexpected LICENSE for {cpv}")
        manifest = str(Path(config["ebuild"]).with_name("Manifest"))
        path = release.get(name, row["sha256"], row["size"])
        check_manifest(release.get(manifest).read_text(), "DIST", path.name, path.read_bytes())

        upstream = []
        with tarfile.open(path) as archive:
            hashes, spans, contents, unselected = selections(archive, target)
            for member, ranges in spans.items():
                full = target["root"] + "/" + member
                data = contents[member]
                for suffix, content in excerpts(data, ranges):
                    upstream.append(save(full + suffix, content))

        texts = {}
        for token in [license.removesuffix("+"), *target.get("additional_texts", [])]:
            text = "gentoo/licenses/" + token
            texts[token] = save(text, release.get(text).read_bytes())
        owners[cpv] = dict(license=license, upstream=upstream, texts=texts,
                           exceptions=target["exceptions"])
        audit[cpv] = dict(archive=name, use=config["use"], members=hashes,
                          unselected=unselected)

    evidence = {"owners": owners, "packages": {}}
    for file, value in [("owners.json", evidence), ("members.json", audit)]:
        (out / file).write_text(json.dumps(value, indent=2) + "\n")
    return evidence


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--fetch", action="store_true")
    args = parser.parse_args()
    prepare(args.cache, args.out, args.fetch)
