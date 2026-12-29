"""Prepare private draft target notices for wave 30, part 5."""

import argparse
import io
import json
import sys
import tarfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "part3"))
from extract_part3 import REPO, SOURCE, digest, excerpts, load

PART = (
    REPO + "/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e/"
    "gentoo-debug/recovery-20261230/w001/part-01"
)
MANIFEST = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"
TARGETS = json.loads((HERE / "targets.json").read_bytes())


def selected(data, row):
    # Index once even for the hundreds of Prolog inputs. Never unpack paths.
    wanted = {row["root"] + "/" + p: ranges for p, ranges in row["members"].items()}
    found = {}
    with tarfile.open(fileobj=io.BytesIO(data)) as archive:
        for entry in archive:
            name = entry.name
            if name not in wanted:
                continue
            if name in found or not entry.isfile():
                raise ValueError(f"expected one regular member: {name}")
            found[name] = archive.extractfile(entry).read()
    for name, ranges in wanted.items():
        if name not in found:
            raise ValueError(f"missing member: {name}")
        for suffix, fragment in excerpts(found[name], ranges):
            yield name + suffix, fragment


def prepare(cache, out, fetch=False):
    out.mkdir(parents=True)
    public = cache / "wave30"
    manifest = load(public / "SHA256SUMS", PART + "/SHA256SUMS", MANIFEST, fetch)
    hashes = dict(line.split("  ", 1)[::-1] for line in manifest.decode().splitlines())

    def save(name, data):
        path = out / "wave30part5" / name
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("xb") as stream:
            stream.write(data)
        return {"path": path.relative_to(out).as_posix(), "sha256": digest(data)}

    generic = {}
    owners = {}
    for row in TARGETS:
        name = row["file"]
        data = load(cache / name, SOURCE + "/" + name, row["sha256"], fetch, row["size"])
        upstream = []
        texts = {}
        for member, fragment in selected(data, row):
            item = save(member, fragment)
            if member == "liblockfile-1.17/licenses/LGPL-2":
                texts["LGPL-2"] = item
            else:
                upstream.append(item)
        for token in row["public_texts"]:
            if token not in generic:
                path = f"notices/{token}.txt"
                text = load(public / path, PART + "/" + path, hashes[path], fetch)
                generic[token] = save(path, text)
            texts[token] = generic[token]
        owners[row["cpv"]] = {
            "license": row["license"],
            "upstream": upstream,
            "texts": texts,
            "exceptions": row["exceptions"],
        }
    (out / "owners.json").write_text(json.dumps({"owners": owners}, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch", action="store_true", help="download missing cache files")
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    prepare(args.cache, args.out, args.fetch)
