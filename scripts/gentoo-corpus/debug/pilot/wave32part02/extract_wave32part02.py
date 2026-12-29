"""Stage private wave 32 part 02 notice evidence from verified archives."""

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
LGPL2 = "bb92e237bee292e44f09042f1ac4217cf250762aa4bcfae08f93a39a3f9a774f"
TARGETS = json.loads((HERE / "targets.json").read_bytes())
EXTENSIONS = (".c", ".h", ".y", ".l", ".cpp", ".xpm", ".inc", ".cc", ".c.in", ".h.in")
CREDIT = re.compile(
    rb"copyright|\(c\)\s*\d{4}|written by|\bauthor:|contributed by|taken from|"
    rb"borrowed from|adapted from|all rights reserved",
    re.I,
)
TERMS = re.compile(
    rb"general public|licen[cs]e\b|special exception|permission (?:is|to)|"
    rb"public domain|redistribut|\bGPL\b",
    re.I,
)


def comments(data):
    # Match whole blocks even after declarations (notably the Bison skeletons).
    for match in re.finditer(rb"/\*.*?\*/", data, re.S):
        if CREDIT.search(match[0]) or TERMS.search(match[0]):
            yield f".B{match.start()}-{match.end()}", match[0]


def members(archive, row):
    docs = row["members"]
    prefix = row["root"] + "/"
    found = {}
    with tarfile.open(fileobj=io.BytesIO(archive)) as tar:
        for item in tar:
            if not item.name.startswith(prefix):
                continue
            name = item.name[len(prefix) :]
            if name not in docs and not name.endswith(EXTENSIONS):
                continue
            if (
                not item.isfile()
                or name in found
                or item.size > 16 << 20
                or any(p in ("", ".", "..") for p in name.split("/"))
            ):
                raise ValueError(f"unsafe or duplicate member: {name}")
            found[name] = tar.extractfile(item).read()
    missing = docs.keys() - found.keys()
    if missing:
        raise ValueError(f"missing members: {sorted(missing)}")
    return dict(sorted(found.items()))


def fingerprint(files):
    # One compact commitment to all full member hashes, including gaps.
    pairs = [[name, digest(data)] for name, data in sorted(files.items())]
    return digest(json.dumps(pairs, separators=(",", ":")).encode())


def prepare(cache, out, fetch=False):
    out.mkdir(parents=True, mode=0o700)
    public = cache / "recovery-20261230"
    manifest = load(public / "SHA256SUMS", PART + "/SHA256SUMS", MANIFEST, fetch)
    hashes = dict(line.split("  ", 1)[::-1] for line in manifest.decode().splitlines())
    owners, inventory, generic = {}, {}, {}

    def save(name, data):
        path = out / "wave32part02" / name
        if not data.strip() or b"\0" in data:
            raise ValueError(f"invalid notice: {name}")
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("xb") as stream:
            stream.write(data)
        return {"path": path.relative_to(out).as_posix(), "sha256": digest(data)}

    for row in TARGETS:
        cpv, path = row["cpv"], row["file"]
        archive = load(
            cache / path, SOURCE + "/" + path, row["sha256"], fetch, row["size"]
        )
        files = members(archive, row)
        if fingerprint(files) != row["members_sha256"]:
            raise ValueError(f"member hash mismatch: {cpv}")
        upstream = []
        inventory[cpv] = {}
        for name, data in files.items():
            if name in row["members"]:
                parts = excerpts(data, row["members"][name])
            else:
                parts = comments(data)
            pieces = list(parts)
            selected = b"\n".join(body for _, body in pieces)
            items = [
                save(row["root"] + "/" + name + suffix, body) for suffix, body in pieces
            ]
            upstream.extend(items)
            inventory[cpv][name] = {
                "sha256": digest(data),
                "excerpts": items,
                "credit_marker": bool(CREDIT.search(selected)),
                "terms_marker": bool(TERMS.search(selected)),
            }
        texts = {}
        for token in [row["license"].rstrip("+"), *row["extra"]]:
            if token not in generic:
                name = f"notices/{token}.txt"
                if token == "LGPL-2":
                    source = "gentoo/licenses/LGPL-2"
                    data = load(cache / source, SOURCE + "/" + source, LGPL2, fetch)
                else:
                    data = load(public / name, PART + "/" + name, hashes[name], fetch)
                generic[token] = save(name, data)
            texts[token] = generic[token]
        owners[cpv] = {
            "license": row["license"],
            "upstream": upstream,
            "texts": texts,
            "exceptions": row["exceptions"],
        }
    for name, obj in [("inventory", inventory), ("owners", {"owners": owners})]:
        (out / (name + ".json")).write_text(json.dumps(obj, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--fetch", action="store_true", help="fetch missing cache entries"
    )
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    prepare(args.cache, args.out, args.fetch)
