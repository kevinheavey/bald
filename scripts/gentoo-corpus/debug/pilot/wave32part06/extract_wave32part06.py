"""Stage private target evidence from pinned sources for review_notices.py."""

import argparse
import io
import json
import re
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
SUPPLEMENTS = {
    "MIT": "26cdf980ed11f87819546da0ac9ba8aff92898bf55848b881b0aca498b078c43",
    "LGPL-2": "bb92e237bee292e44f09042f1ac4217cf250762aa4bcfae08f93a39a3f9a774f",
}
CODE = (".c", ".cc", ".C", ".h", ".h.in", ".l", ".y")
COMMENT = re.compile(rb"/\*.*?\*/|(?:^[ \t]*//[^\n]*(?:\n|$))+", re.M | re.S)
MARK = re.compile(
    rb"copyright|\(c\)\s*\d{4}|public.domain|special exception|permission (?:is|to use)"
    rb"|licensed under|free software|all rights reserved|@author|author:", re.I
)


def ranges(data):
    spans = []
    for match in COMMENT.finditer(data):
        if MARK.search(match[0]):
            start = data.count(b"\n", 0, match.start()) + 1
            end = start + match[0].rstrip(b"\n").count(b"\n")
            spans.append(f"{start}-{end}")
    return " ".join(spans)


def scan(archive, row):
    root = row["root"] + "/"
    selected = row["members"].copy()
    files = {}
    with tarfile.open(fileobj=io.BytesIO(archive)) as tar:
        for entry in tar:
            if not entry.name.startswith(root):
                continue
            name = entry.name[len(root):]
            if name not in selected and not name.endswith(CODE):
                continue
            if name in files or not entry.isfile() or entry.size > 16 << 20:
                raise ValueError(f"expected one small regular member: {name}")
            data = tar.extractfile(entry).read()
            spans = selected.pop(name, None)
            if spans is None:
                spans = ranges(data)
            files[name] = (data, spans)
    if selected:
        raise ValueError(f"missing members: {sorted(selected)}")
    return {
        name: {"sha256": digest(data), "lines": spans}
        for name, (data, spans) in sorted(files.items())
    }, files


def fingerprint(index):
    return digest(json.dumps(index, sort_keys=True).encode())


def prepare(cache, out, fetch=False):
    out.mkdir(mode=0o700, parents=True)
    public = cache / "public"
    manifest = load(public / "SHA256SUMS", PART + "/SHA256SUMS", MANIFEST, fetch)
    hashes = dict(line.split("  ", 1)[::-1] for line in manifest.decode().splitlines())
    owners, inventory, generic = {}, {}, {}

    def save(name, data):
        path = out / HERE.name / name
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("xb") as stream:
            stream.write(data)
        return {"path": path.relative_to(out).as_posix(), "sha256": digest(data)}

    def text(token):
        if token not in generic:
            if token in SUPPLEMENTS:
                name = "gentoo/licenses/" + token
                data = load(cache / name, SOURCE + "/" + name, SUPPLEMENTS[token], fetch)
            else:
                name = f"notices/{token}.txt"
                data = load(public / name, PART + "/" + name, hashes[name], fetch)
            generic[token] = save(name, data)
        return generic[token]

    for row in json.loads((HERE / "targets.json").read_bytes()):
        cpv, name = row["cpv"], row["file"]
        archive = load(cache / name, SOURCE + "/" + name, row["sha256"], fetch, row["size"])
        index, files = scan(archive, row)
        if fingerprint(index) != row["inventory_sha256"]:
            raise ValueError(f"member or selection mismatch: {cpv}")
        inventory[cpv] = index
        upstream = []
        for name in index:
            for suffix, data in excerpts(*files[name]):
                upstream.append(save(f'{row["root"]}/{name}{suffix}', data))
        upstream.extend(text(token) for token in row["extra"])
        owners[cpv] = {
            "license": row["license"],
            "upstream": upstream,
            "texts": {token: text(token) for token in row["texts"]},
            "exceptions": row["exceptions"],
        }
    for name, data in (("owners", {"owners": owners}), ("members", inventory)):
        (out / f"{name}.json").write_text(json.dumps(data, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch", action="store_true")
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    prepare(args.cache, args.out, args.fetch)
