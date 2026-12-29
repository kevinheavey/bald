"""Prepare private target owner evidence from the seven pinned source archives."""

import argparse
import hashlib
import io
import json
import subprocess
import tarfile
from pathlib import Path

REPO = "https://huggingface.co/datasets/kheavey/gentoo-linker-corpus"
SOURCE = REPO + "-sources/resolve/d816a027f196fc4fa25e17e3fa50815deac0e394"
PART = (
    REPO + "/resolve/ccdc15369331c3f30017552b19ee2e2250848f6e/"
    "gentoo-debug/recovery-20261229-b/w001/part-01"
)
MANIFEST = "007cee97735b379933ba6a0880298b8872a81e5b8722f694b1a46fe5d8af035f"
TARGETS = json.loads(Path(__file__).with_name("targets.json").read_bytes())


def digest(data):
    return hashlib.sha256(data).hexdigest()


def load(path, url, expected, fetch, size=None):
    if fetch and not path.exists():
        data = subprocess.check_output(["curl", "-qfsSL", url])
    else:
        data = path.read_bytes()
    if digest(data) != expected or (size is not None and len(data) != size):
        raise ValueError(f"source mismatch: {path}")
    if not path.exists():
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("xb") as stream:
            stream.write(data)
    return data


def member(archive, name):
    outer, _, inner = name.partition("!")
    with tarfile.open(fileobj=io.BytesIO(archive)) as tar:
        matches = [item for item in tar if item.name == outer]
        if len(matches) != 1 or not matches[0].isfile():
            raise ValueError(f"expected one regular member: {outer}")
        data = tar.extractfile(matches[0]).read()
    return member(data, inner) if inner else data


def excerpts(data, ranges):
    if ranges == "all":
        yield "", data
        return
    lines = data.splitlines(keepends=True)
    for span in ranges.split():
        start, end = map(int, span.split("-"))
        if not 1 <= start <= end <= len(lines):
            raise ValueError(f"invalid line range: {span}")
        yield f".L{span}", b"".join(lines[start - 1 : end])


def prepare(cache, out, fetch=False):
    out.mkdir(parents=True)
    public = cache / "public"
    manifest = load(public / "SHA256SUMS", PART + "/SHA256SUMS", MANIFEST, fetch)
    hashes = dict(line.split("  ", 1)[::-1] for line in manifest.decode().splitlines())
    owners = {}

    def save(name, data):
        path = out / "part3" / name
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("xb") as stream:
            stream.write(data)
        return {"path": path.relative_to(out).as_posix(), "sha256": digest(data)}

    generic = {}
    for row in TARGETS:
        name = row["file"]
        archive = load(cache / name, SOURCE + "/" + name, row["sha256"], fetch, row["size"])
        upstream = []
        texts = {}
        for relative, ranges in row["members"].items():
            full = row["root"] + "/" + relative
            for suffix, data in excerpts(member(archive, full), ranges):
                item = save(full + suffix, data)
                if relative == "gnu.fnmatch.tar.gz!COPYING.LIB":
                    texts["LGPL-2"] = item
                else:
                    upstream.append(item)
        for token in row["texts"]:
            if token in texts:
                continue
            if token not in generic:
                path = f"notices/{token}.txt"
                data = load(public / path, PART + "/" + path, hashes[path], fetch)
                generic[token] = save(path, data)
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
