"""Collect private, original-byte target notices and a per-member review index."""

import argparse
import io
import json
import re
import sys
import tarfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "part3"))
from extract_part3 import REPO, SOURCE, digest, load

PART = (
    REPO + "/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e/"
    "gentoo-debug/recovery-20261230/w001/part-01"
)
MANIFEST = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"
TARGETS = json.loads(Path(__file__).with_name("targets.json").read_bytes())
CODE = re.compile(
    r"\.(?:c|cc|cpp|cxx|h|hpp|hxx|py|pl|proto|y|map|rev|tm2|xml|dlg|alias|po|pot|in\.h|h\.in)$"
)
MARK = re.compile(
    rb"copyright|public domain|redistribution and use|special exception|permission to "
    rb"(?:use|link)|permission is hereby|SPDX-License|general public license|"
    rb"all rights reserved|\(c\) +\d{4}|re-implementation by",
    re.I,
)
BLOCK = re.compile(
    rb'""".*?"""|' rb"/\*.*?\*/|<!--.*?-->|(?:^[ \t]*(?://|\#)[^\n]*(?:\n|$))+",
    re.S | re.M,
)


BUILD = re.compile(rb"(?:^[ \t]*(?:#|dnl|%)[^\n]*(?:\n|$))+", re.M)


def select(name, data, row):
    if name in row["whole"]:
        yield 0, len(data)
    elif name in row["lines"]:
        start, end = map(int, row["lines"][name].split("-"))
        lines = data.splitlines(keepends=True)
        if not 1 <= start <= end <= len(lines):
            raise ValueError(name)
        yield len(b"".join(lines[: start - 1])), len(b"".join(lines[:end]))
    elif CODE.search(name):
        for match in BLOCK.finditer(data):
            if MARK.search(match[0]):
                yield match.span()
    elif b"special exception" in data.lower():
        for match in BUILD.finditer(data):
            if MARK.search(match[0]):
                yield match.span()


def collect(archive, row, save):
    inventory = {}
    upstream = {}
    with tarfile.open(fileobj=io.BytesIO(archive)) as tar:
        for item in tar:
            if item.isdir():
                continue
            root, _, name = item.name.partition("/")
            if root != row["root"] or name in inventory or not item.isfile():
                raise ValueError(f"unexpected member: {item.name}")
            data = tar.extractfile(item).read()
            record = inventory[name] = {"sha256": digest(data), "ranges": []}
            for start, end in select(name, data, row):
                block = data[start:end]
                key = digest(block)
                if key not in upstream:
                    suffix = "" if name in row["whole"] else f".B{start}-{end}"
                    upstream[key] = save(item.name + suffix, block)
                record["ranges"].append([start, end, key])
            if not record["ranges"]:
                record["gap"] = (
                    "no selected header" if CODE.search(name) else "outside scan"
                )
            elif not any(
                re.search(
                    rb"(?i)public domain|permission|redistribut|license|COPYING",
                    data[a:b],
                )
                for a, b, _ in record["ranges"]
            ):
                record["gap"] = "attribution only"
            if b"see LICENSE" in data and name.endswith(".py"):
                record["gap"] = "external LICENSE reference"
            if b"automatically created by" in data[:500]:
                record["generated"] = True
            if b"special exception" in data.lower():
                record["exception_in_selection"] = sum(
                    data[a:b].lower().count(b"special exception")
                    for a, b, _ in record["ranges"]
                ) == data.lower().count(b"special exception")
    required = set(row["whole"]) | row["lines"].keys()
    if required - inventory.keys():
        raise ValueError(required - inventory.keys())
    pins = {name: rec["sha256"] for name, rec in inventory.items()}
    if digest(json.dumps(pins, sort_keys=True).encode()) != row["members_sha256"]:
        raise ValueError(f"member hashes: {row['cpv']}")
    return list(upstream.values()), inventory


def prepare(cache, out, fetch=False):
    out.mkdir(parents=True)
    public = cache / "public"
    manifest = load(public / "SHA256SUMS", PART + "/SHA256SUMS", MANIFEST, fetch)
    hashes = dict(line.split("  ", 1)[::-1] for line in manifest.decode().splitlines())
    owners, members, generic = {}, {}, {}

    def save(name, data):
        path = out / "wave32part05" / name
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("xb") as stream:
            stream.write(data)
        return {"path": path.relative_to(out).as_posix(), "sha256": digest(data)}

    for row in TARGETS:
        cpv, name = row["cpv"], row["file"]
        archive = load(
            cache / name, SOURCE + "/" + name, row["sha256"], fetch, row["size"]
        )
        upstream, members[cpv] = collect(archive, row, save)
        texts = {}
        for token in row["texts"]:
            if token not in generic:
                path = f"notices/{token}.txt"
                data = load(public / path, PART + "/" + path, hashes[path], fetch)
                generic[token] = save(path, data)
            texts[token] = generic[token]
        owners[cpv] = dict(
            license=row["license"],
            exceptions=row["exceptions"],
            upstream=upstream,
            texts=texts,
        )
    for name, value in (("owners", owners), ("members", members)):
        (out / f"{name}.json").write_text(json.dumps({name: value}, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch", action="store_true")
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    prepare(args.cache, args.out, args.fetch)
