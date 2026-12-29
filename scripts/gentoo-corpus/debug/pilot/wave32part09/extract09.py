"""Extract private notice candidates from the nine pinned wave 32 archives."""

import argparse
import io
import json
from pathlib import Path
import re
import sys
import tarfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from pilot.part2 import extract as pilot
from review_notices import decode, sha

PUBLIC = "74401795299e7be1654b8dd0f72a8b41ab0f639e"
PART = "gentoo-debug/recovery-20261230/w001/part-01"
PART_SUM = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"
TARGETS = decode((HERE / "targets.json").read_bytes())
NATIVE = re.compile(
    r"\.(?:c|cc|cpp|cxx|h|hpp|hxx|qpp|lpp|ypp|lex|l|y|s)(?:\.in)?$", re.I
)
COMMENT = re.compile(rb"/\*.*?\*/|(?:^[ \t]*//[^\n]*(?:\n|$))+", re.M | re.S)
CREDIT = re.compile(
    rb"copyright\s*(?:\(c\)|\d)|\(c\) +(?:by|\d)|public domain|\bwritten by", re.I
)
TERMS = re.compile(
    rb"general public license|redistribution and use|permission (?:is|to)|"
    rb"public domain|Boost Software License|license to copy|special exception|SPDX-License-Identifier",
    re.I,
)


def inventory(archive, target):
    members = {}
    prefix = target["root"] + "/"
    for entry in archive:
        if not entry.isfile():
            continue
        name = entry.name
        if not name.startswith(prefix) or ".." in name.split("/") or name in members:
            raise ValueError(f"invalid member: {name}")
        members[name] = archive.extractfile(entry).read()
    hashes = {name: sha(data) for name, data in members.items()}
    if sha(json.dumps(hashes, sort_keys=True).encode()) != target["members_sha256"]:
        raise ValueError(f"member inventory mismatch: {prefix}")
    return {name[len(prefix) :]: data for name, data in sorted(members.items())}


def select(name, data, documents):
    if name in documents:
        span = documents[name]
        if not span:
            return [("", data)], []
        start, end = map(int, span.split("-"))
        lines = data.splitlines(keepends=True)
        if not 1 <= start <= end <= len(lines):
            raise ValueError(f"bad range: {name}")
        return [(span, b"".join(lines[start - 1 : end]))], []
    if name.endswith(".m4") and b"special exception" in data:
        # The bundled aclocal repeats the individual macro grants.
        spans = []
        lines = data.splitlines(keepends=True)
        for i, line in enumerate(lines):
            if b"special exception" in line:
                start = i - 2
                end = i + 4
                if start < 0 or b"rest of that program" not in lines[end - 1]:
                    raise ValueError(name)
                spans.append((f"{start + 1}-{end}", b"".join(lines[start:end])))
        return spans, []
    if not NATIVE.search(name):
        return [], ["outside scan"]
    spans = []
    remaining = bytearray(data)
    for match in COMMENT.finditer(data):
        block = match.group()
        if CREDIT.search(block) or TERMS.search(block):
            spans.append((f"bytes-{match.start()}-{match.end()}", block))
            remaining[match.start() : match.end()] = b" " * len(block)
    gaps = []
    selected = b"\n".join(block for _, block in spans)
    if not CREDIT.search(selected):
        gaps.append("check attribution")
    if not TERMS.search(selected):
        gaps.append("check grant")
    if CREDIT.search(remaining) or TERMS.search(remaining):
        gaps.append("inspect additional markers")
    return spans, gaps


def build(cache, out, fetch=False):
    source = f"{pilot.DATASET}-sources/resolve/{pilot.SOURCE}"
    public = f"{pilot.DATASET}/resolve/{PUBLIC}/{PART}"
    sums = pilot.index(
        pilot.verified(cache, source, "SHA256SUMS", pilot.SOURCE_SUM, fetch)
    )
    part = pilot.index(
        pilot.verified(cache / "part", public, "SHA256SUMS", PART_SUM, fetch)
    )
    result = dict(
        source_revision=pilot.SOURCE,
        public_revision=PUBLIC,
        part=PART,
        packages={},
        owners={},
        archives={},
    )
    files = {}

    def read(path):
        return pilot.verified(cache, source, path, sums[path], fetch)

    def record(path, data):
        path = f"wave32part09/{path}"
        if not data.strip() or b"\0" in data or files.setdefault(path, data) != data:
            raise ValueError(path)
        return dict(path=path, sha256=sha(data))

    for cpv, target in TARGETS.items():
        expression = target["license"]
        folder = "gentoo/" + re.split(r"-(?=\d)", cpv, 1)[0]
        recipe = cpv.split("/")[1] + ".ebuild"
        manifest = read(f"{folder}/Manifest").decode()
        ebuild = read(f"{folder}/{recipe}")
        pilot.check_manifest(manifest, "EBUILD", recipe, ebuild)
        if f'LICENSE="{expression}"' not in ebuild.decode().splitlines():
            raise ValueError(f"LICENSE mismatch: {cpv}")
        patches = {}
        for row in manifest.splitlines():
            kind, name, *_ = row.split()
            if kind == "AUX" and name.endswith(".patch"):
                key = f"{folder}/files/{name}"
                pilot.check_manifest(manifest, kind, name, read(key))
                patches[key] = sums[key]
        path = target["file"]
        raw = read(path)
        if sums[path] != target["sha256"] or len(raw) != target["size"]:
            raise ValueError(path)
        pilot.check_manifest(manifest, "DIST", Path(path).name, raw)
        with tarfile.open(fileobj=io.BytesIO(raw)) as archive:
            members = inventory(archive, target)
        docs = {s.partition(":")[0]: s.partition(":")[2] for s in target["documents"]}
        context = target.get("context", {})
        if (docs.keys() | context.keys()) - members.keys():
            raise ValueError(f"missing documents: {cpv}")
        upstream = []
        index = {}
        for name, data in members.items():
            spans, gaps = select(name, data, docs)
            for span in context.get(name, []):
                extra, _ = select(name, data, {name: span})
                spans.extend(extra)
            excerpts = []
            for span, block in spans:
                suffix = f".{span}.txt" if span else ""
                item = record(f"{target['root']}/{name}{suffix}", block)
                upstream.append(item)
                excerpts.append(item["path"])
            index[name] = dict(sha256=sha(data), excerpts=excerpts, gaps=gaps)
        texts = {}
        tokens = set(re.findall(r"[A-Za-z][\w.-]*", expression))
        for token in sorted(tokens.union(target["additional"])):
            notice = f"notices/{token}.txt"
            if notice in part:
                data = pilot.verified(
                    cache / "part", public, notice, part[notice], fetch
                )
                texts[token] = record("part/" + notice, data)
            else:
                key = "gentoo/licenses/" + token
                texts[token] = record(key, read(key))
        result["owners"][cpv] = dict(
            license=expression,
            texts=texts,
            upstream=upstream,
            exceptions=[target["review"]],
        )
        result["archives"][cpv] = dict(
            path=path,
            size=len(raw),
            sha256=sha(raw),
            root=target["root"],
            patches=patches,
            members=index,
        )
    out.mkdir(parents=True, mode=0o700)
    for path, data in files.items():
        dest = out / "sources" / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
    (out / "evidence.json").write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch", action="store_true")
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    build(args.cache, args.out, args.fetch)
