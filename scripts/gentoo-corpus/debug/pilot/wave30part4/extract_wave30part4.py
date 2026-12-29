"""Extract private Notices4 attribution and provenance from pinned releases."""

import argparse
import io
import json
from pathlib import Path
import sys
import tarfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent.parent))
from pilot.part2.extract import DATASET, SOURCE, SOURCE_SUM, check_manifest, index, sha, verified
from pilot.part3.extract_part3 import excerpts

PART = (
    DATASET + "/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e/"
    "gentoo-debug/recovery-20261230/w001/part-01"
)
PART_SUM = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"
TARGETS = json.loads((HERE / "targets.json").read_bytes())


def selected(row, data):
    if not row["root"]:
        name = Path(row["file"]).name
        if list(row["members"]) != [name]:
            raise ValueError("expected raw source filename")
        yield name, data, row["members"][name]
        return
    with tarfile.open(fileobj=io.BytesIO(data)) as archive:
        members = {}
        for item in archive:
            if item.name in members:
                raise ValueError(f"duplicate member {item.name}")
            members[item.name] = item
        for name, spans in row["members"].items():
            full = row["root"] + "/" + name
            item = members[full]
            if not item.isfile():
                raise ValueError(f"expected regular member {full}")
            yield full, archive.extractfile(item).read(), spans


def prepare(cache, out, fetch=False):
    out.mkdir(parents=True)

    def release(folder, url, pin):
        hashes = index(verified(folder, url, "SHA256SUMS", pin, fetch))
        return lambda name: verified(folder, url, name, hashes[name], fetch)

    source = release(cache, DATASET + "-sources/resolve/" + SOURCE, SOURCE_SUM)
    public = release(cache / "public", PART, PART_SUM)
    owners, provenance, texts = {}, {}, {}

    def save(name, data):
        path = out / "wave30part4" / name
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("xb") as stream:
            stream.write(data)
        return {"path": path.relative_to(out).as_posix(), "sha256": sha(data)}

    for row in TARGETS:
        cpv = row["cpv"]
        category, pf = cpv.split("/")
        package = f"gentoo/{category}/{pf.split('-')[0]}"
        manifest = source(package + "/Manifest").decode()
        inputs = {}

        def checked(kind, path):
            data = source(path)
            check_manifest(manifest, kind, Path(path).name, data)
            inputs[path] = {"size": len(data), "sha256": sha(data)}
            return data

        ebuild = checked("EBUILD", f"{package}/{pf}.ebuild")
        if f'LICENSE="{row["license"]}"' not in ebuild.decode().splitlines():
            raise ValueError(f"unexpected LICENSE for {cpv}")
        for patch in row["patches"]:
            checked("AUX", f"{package}/files/{patch}")
        archive = checked("DIST", row["file"])
        members = {}
        upstream = []
        for name, data, spans in selected(row, archive):
            items = [save(name + suffix, part) for suffix, part in excerpts(data, spans)]
            members[name] = {"sha256": sha(data), "ranges": spans, "excerpts": items}
            upstream.extend(items)
        provenance[cpv] = {"inputs": inputs, "members": members}
        licenses = {}
        for term in row["license"].split() + row["additional"]:
            token = term.removesuffix("+")
            if token not in texts:
                if token in {"GPL-2", "GPL-3", "LGPL-2.1"}:
                    path = f"notices/{token}.txt"
                    texts[token] = save(path, public(path))
                else:
                    path = f"gentoo/licenses/{token}"
                    texts[token] = save(path, source(path))
            licenses[token] = texts[token]
        owners[cpv] = {
            "license": row["license"],
            "upstream": upstream,
            "texts": licenses,
            "exceptions": row["exceptions"],
        }
    for name, data in (("owners", {"owners": owners}), ("provenance", provenance)):
        (out / f"{name}.json").write_text(json.dumps(data, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch", action="store_true")
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    prepare(args.cache, args.out, args.fetch)
