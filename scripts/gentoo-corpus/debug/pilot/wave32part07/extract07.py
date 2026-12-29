"""Private wave 32 part 07 target evidence. Never infer capture approvals."""

import argparse
import json
from pathlib import Path
import re
import sys
import tarfile
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import sources
from pilot.part2.extract import DATASET, check_manifest, index, sha, verified

PUBLIC = "74401795299e7be1654b8dd0f72a8b41ab0f639e"
PART = "gentoo-debug/recovery-20261230/w001/part-01"
SUM = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"
TARGETS = json.loads(Path(__file__).with_name("targets.json").read_bytes())
CODE = {".c", ".cc", ".cpp", ".h", ".hh", ".hpp", ".y", ".yy", ".l", ".ll", ".S"}
COMMENT = re.compile(rb"/\*.*?\*/|(?:^[ \t]*//[^\n]*(?:\n|$))+", re.M | re.S)
MARK = re.compile(rb"copyright|licen[sc]e|permission to|redistribution and use|"
                  rb"public domain|special exception|exemption|\(c\) [12]\d{3}", re.I)


def scan(path, target):
    """Bind paths, full member hashes and exact byte slices in a single digest."""
    wanted = target["members"].copy()
    inventory = {}
    pieces = {}
    with tarfile.open(path, mode="r|*") as archive:
        for member in archive:
            name = member.name.removeprefix(target["root"] + "/")
            if name not in wanted and Path(name).suffix not in CODE:
                continue
            if not member.isfile():
                continue
            if name == member.name or name in inventory or ".." in Path(name).parts:
                raise ValueError(f"unexpected member {member.name}")
            data = archive.extractfile(member).read()
            spans = []
            if name in wanted:
                selections = wanted.pop(name)
                if selections is None:
                    spans.append((0, len(data)))
                else:
                    rows = data.splitlines(keepends=True)
                    for first, last in selections:
                        if not 1 <= first <= last <= len(rows):
                            raise ValueError(name)
                        start = sum(map(len, rows[:first - 1]))
                        end = sum(map(len, rows[:last]))
                        spans.append((start, end))
            else:
                for match in COMMENT.finditer(data):
                    if MARK.search(match[0]):
                        spans.append(match.span())
            row = {"sha256": sha(data), "ranges": []}
            inventory[name] = row
            for start, end in spans:
                piece = data[start:end]
                row["ranges"].append([start, end, sha(piece)])
                pieces[f"{name}.{start}-{end}.txt"] = piece
    if wanted:
        raise ValueError(f"missing regular members {sorted(wanted)}")
    digest = sha(json.dumps(inventory, sort_keys=True).encode())
    if digest != target["inventory"]:
        raise ValueError(f"member inventory mismatch for {path.name}: {digest}")
    return inventory, pieces


def build(cache, out, fetch=False):
    release = sources.Release(cache, offline=not fetch)
    public = f"{DATASET}/resolve/{PUBLIC}/{PART}"
    part = cache / PUBLIC / PART
    sums = index(verified(part, public, "SHA256SUMS", SUM, fetch))
    owners, archives, files = {}, {}, {}

    def record(name, data):
        files[name] = data
        return {"path": "wave32part07/" + name, "sha256": sha(data)}

    for cpv, target in TARGETS.items():
        with tempfile.TemporaryDirectory() as tmp:
            stage = Path(tmp)
            release.stage(cpv, None, stage)
            recipe = json.loads((stage / "recipe.json").read_bytes())
            archive, = recipe["archives"]
            ebuild = stage / "tree" / recipe["configurations"][0]["ebuild"].removeprefix("gentoo/")
            manifest = ebuild.with_name("Manifest").read_text()
            check_manifest(manifest, "EBUILD", ebuild.name, ebuild.read_bytes())
            expression = archive["license"]
            if f'LICENSE="{expression}"' not in ebuild.read_text().splitlines():
                raise ValueError(f"LICENSE mismatch for {cpv}")
            path = stage / "build/distfiles" / archive["file"]
            check_manifest(manifest, "DIST", path.name, path.read_bytes())
            inventory, pieces = scan(path, target)
            archives[cpv] = {**archive, "root": target["root"], "members": inventory}

        texts = {}
        for token in expression.replace("+", "").split() + target.get("extra", []):
            name = f"notices/{token}.txt"
            if name in sums:
                data = verified(part, public, name, sums[name], fetch)
            else:
                data = release.get("gentoo/licenses/" + token).read_bytes()
            texts[token] = record(name, data)
        owners[cpv] = {
            "license": expression,
            "upstream": [record(f"{cpv}/{name}", data) for name, data in sorted(pieces.items())],
            "texts": texts,
            "exceptions": [target["review"]],
        }

    out.mkdir(parents=True)
    for name, data in files.items():
        dest = out / "sources/wave32part07" / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
    result = dict(owners=owners, source_revision=sources.REV, public_revision=PUBLIC, part=PART)
    (out / "evidence.json").write_text(json.dumps(result, indent=2) + "\n")
    (out / "archives.json").write_text(json.dumps(archives, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--fetch", action="store_true")
    args = parser.parse_args()
    build(args.cache, args.out, args.fetch)
