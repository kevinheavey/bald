# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow>=17"]
# ///
"""Prepare private Wave 35 part 03 notice evidence. Offline unless --fetch is set."""

import argparse
from http.client import HTTPException
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from pilot.part2.extract import DATASET, check_manifest, index, sha, verified
from pilot.part3.extract_part3 import excerpts
from review_notices import decode
from sources import REV, SUMS, Release

PUBLIC = "74401795299e7be1654b8dd0f72a8b41ab0f639e"
PART = "gentoo-debug/recovery-20261230/w001/part-01"
PART_SUM = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"
TARGETS = decode(Path(__file__).with_name("targets.json").read_bytes())
CODE = (".c", ".cc", ".cpp", ".h", ".hh", ".hpp", ".h.in", ".l", ".lex", ".y", ".gperf")


def pilot(cache, release, fetch):
    """Cross-check the public pilot, without treating its cases as our targets."""
    folder = cache / PUBLIC / PART
    url = f"{DATASET}/resolve/{PUBLIC}/{PART}"
    sums = index(verified(folder, url, "SHA256SUMS", PART_SUM, fetch))

    def read(name):
        return verified(folder, url, name, sums[name], fetch)

    info = decode(read("provenance.json"))
    if info["sources"] != REV or info["release_files"]["src/SHA256SUMS"] != SUMS:
        raise ValueError("pilot and source release disagree")
    for name in ("configurations.parquet", "sources.parquet"):
        if info["release_files"]["src/" + name] != release.hashes[name]:
            raise ValueError(f"pilot index mismatch: {name}")
    for name in ("recipes.json", "base-recipes.json"):
        if any(row["cpv"] in TARGETS for row in decode(read(name))):
            raise ValueError(f"unexpected target in pilot {name}")
    for token in sorted({t for target in TARGETS.values() for t in tokens(target)}):
        name = f"notices/{token}.txt"
        if name in sums and read(name) != release.get("gentoo/licenses/" + token).read_bytes():
            raise ValueError(f"pilot license text mismatch: {token}")


def tokens(target):
    return [target["license"].removesuffix("+"), *target["additional_texts"]]


def recipe(release, cpv, target):
    """Check every indexed configuration, including both libgaminggear USE sets."""
    configs = release.configs[cpv]
    package = re.split(r"-\d", cpv, maxsplit=1)[0]
    directory = "gentoo/" + package
    ebuild = directory + "/" + cpv.split("/")[1] + ".ebuild"
    name = target["archive"]
    if sorted(c["use"] for c in configs) != target["uses"] or any(
        c["base_recipe"] or c["ebuild"] != ebuild
        or c["ebuild_sha256"] != release.hashes[ebuild] or c["files"] != [name]
        for c in configs
    ):
        raise ValueError(f"unexpected configuration for {cpv}")
    if {path for owner, path in release.sources if owner == cpv} != {name}:
        raise ValueError(f"unexpected distfiles for {cpv}")
    row = release.sources[cpv, name]
    if any(row[key] != target[key] for key in ("license", "size", "sha256")):
        raise ValueError(f"unexpected source row for {cpv}")

    manifest = directory + "/Manifest"
    text = release.get(manifest).read_text()
    keys = [tuple(line.split()[:2]) for line in text.splitlines()]
    if len(set(keys)) != len(keys):
        raise ValueError(f"duplicate Manifest entry for {cpv}")
    tree = {manifest: release.hashes[manifest]}
    files = {}
    for path in [ebuild, *release.recipe_files[directory]]:
        if path == manifest:
            continue
        data = release.get(path).read_bytes()
        relative = path.removeprefix(directory + "/")
        if path == ebuild:
            kind = "EBUILD"
        else:
            kind = "AUX" if relative.startswith("files/") else "MISC"
        check_manifest(text, kind, relative.removeprefix("files/"), data)
        tree[path] = sha(data)
        files[relative] = data

    # These five ebuilds have simple literal assignments. Never evaluate shell.
    raw = files[Path(ebuild).name].decode()
    assignments = re.findall(r"(?m)^[ \t]*(?:export[ \t]+)?LICENSE\+?=.*$", raw)
    if assignments != [f'LICENSE="{target["license"]}"']:
        raise ValueError(f"unexpected LICENSE for {cpv}")
    if re.search(r"(?m)^[ \t]*(?:export[ \t]+)?RESTRICT\+?=", raw):
        raise ValueError(f"unexpected RESTRICT assignment for {cpv}")

    # All direct and transitive inherits here are literal, single-line lists.
    eclasses = {n for n in target["gentoo"] if n.startswith("eclass/")}
    for relative in sorted(eclasses):
        path = "gentoo/" + relative
        files[relative] = release.get(path).read_bytes()
        tree[path] = sha(files[relative])
    inherited = {
        f"eclass/{token}.eclass"
        for relative in [Path(ebuild).name, *eclasses]
        for line in re.findall(r"(?m)^inherit (.+)$", files[relative].decode())
        for token in line.split()
    }
    if inherited != eclasses:
        raise ValueError(f"unexpected eclasses for {cpv}")
    archive = release.get(name, row["sha256"], row["size"])
    check_manifest(text, "DIST", archive.name, archive.read_bytes())
    return archive, configs, tree, files


def digest(hashes):
    return sha(json.dumps(hashes, sort_keys=True).encode())


def selections(archive, target):
    """Hash every regular member in archive order before taking any excerpts."""
    root = target["root"]
    wanted = {}
    for spans, names in target["ranges"].items():
        if not names.strip() or not spans.strip():
            raise ValueError(f"empty selection for {root}")
        for name in names.split():
            if name in wanted:
                raise ValueError(f"invalid or duplicate selection: {name}")
            wanted[name] = spans

    inventory, contents, seen = {}, {}, set()
    for entry in archive:
        path = entry.name
        if (path.split("/", 1)[0] != root or not path.isprintable()
                or "\\" in path or any(p in ("", ".", "..") for p in path.split("/"))):
            raise ValueError(f"unsafe or unexpected member: {path}")
        if path in seen:
            raise ValueError(f"duplicate member: {path}")
        seen.add(path)
        if entry.isdir():
            continue
        if not entry.isfile() or path == root:
            raise ValueError(f"expected regular member: {path}")
        name = path[len(root) + 1:]
        data = archive.extractfile(entry).read()
        inventory[name] = sha(data)
        if name in wanted:
            contents[name] = data

    missing = wanted.keys() - contents.keys()
    if missing:
        raise ValueError(f"missing regular members: {sorted(missing)}")
    hashes = {name: inventory[name] for name in wanted}
    if digest(hashes) != target["members_sha256"] or digest(inventory) != target["inventory_sha256"]:
        raise ValueError(f"member hash mismatch: {root}")
    return inventory, hashes, wanted, contents


def slices(data, spans):
    """Keep original line endings and isolate short credits in minified or binary files."""
    if spans == "all":
        yield "", data
        return
    byte_ranges = spans.startswith("bytes ")
    previous = 0
    for span in spans.removeprefix("bytes ").split():
        if not re.fullmatch("[0-9]+-[0-9]+", span):
            raise ValueError(f"invalid range: {span}")
        start, end = map(int, span.split("-"))
        if byte_ranges:
            if not previous <= start < end <= len(data):
                raise ValueError(f"invalid byte range: {span}")
            yield ".B" + span, data[start:end]
        elif not previous < start <= end:
            raise ValueError(f"invalid line range: {span}")
        previous = end
    if not previous:
        raise ValueError("missing ranges")
    if not byte_ranges:
        yield from excerpts(data, spans)


def prepare(cache, out, fetch=False):
    if os.path.lexists(out):
        raise ValueError("output must be new")
    release = Release(cache, offline=not fetch)
    pilot(cache, release, fetch)
    for index_name in ("variants.parquet", "problems.parquet"):
        if any(row["cpv"] in TARGETS for row in release.rows(index_name)):
            raise ValueError(f"unexpected target in {index_name}")

    owners, audit, files = {}, {}, {}

    def save(name, data):
        if (not data.strip() or b"\0" in data or len(data) > 16 << 20
                or not name.isprintable() or Path(name).is_absolute() or ".." in Path(name).parts):
            raise ValueError(f"invalid notice: {name}")
        if files.setdefault(name, data) != data:
            raise ValueError(f"conflicting notice: {name}")
        return {"path": "wave35part03/" + name, "sha256": sha(data)}

    for cpv, target in TARGETS.items():
        path, configs, tree, gentoo = recipe(release, cpv, target)
        with tarfile.open(path) as archive:
            inventory, hashes, wanted, contents = selections(archive, target)

        for name, spans in target["gentoo"].items():
            if "gentoo/" + name in wanted:
                raise ValueError(f"conflicting origin: {name}")
            wanted["gentoo/" + name] = spans
            contents["gentoo/" + name] = gentoo[name]

        upstream, origins = [], {}
        for name, spans in wanted.items():
            # The reviewer shows only basenames. Keep directory context for
            # repeated names such as LICENSE, commands.c and aclocal.m4.
            label = target["root"] + "/" + name.replace("/", "__")
            origins[name] = {}
            for suffix, piece in slices(contents[name], spans):
                if label + suffix in files:
                    raise ValueError(f"duplicate excerpt: {label}{suffix}")
                item = save(label + suffix, piece)
                upstream.append(item)
                origins[name][suffix or "all"] = item["sha256"]

        texts = {}
        for token in tokens(target):
            name = "gentoo/licenses/" + token
            texts[token] = save(name, release.get(name).read_bytes())

        owners[cpv] = dict(license=target["license"], upstream=upstream, texts=texts,
                           exceptions=target["exceptions"])
        audit[cpv] = dict(
            revision=REV, archive=target["archive"], sha256=target["sha256"], size=target["size"],
            root=target["root"], license=target["license"],
            use=configs[0]["use"] if len(configs) == 1 else None,
            configurations=configs, tree=tree,
            members=hashes, inventory=inventory, excerpts=origins,
            unselected=sorted(n for n in inventory if n.endswith(CODE) and n not in hashes),
        )

    evidence = {"owners": owners, "packages": {}}
    write_output(out, evidence, audit, files)
    return evidence


def write_output(out, evidence, audit, files):
    """Leave no partial evidence if verification or writing fails."""
    out.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        stage = Path(tmp) / "review"
        stage.mkdir(mode=0o700)
        for name, data in files.items():
            dest = stage / "sources" / "wave35part03" / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            with dest.open("xb") as stream:
                stream.write(data)
        for name, obj in (("owners.json", evidence), ("members.json", audit)):
            (stage / name).write_bytes((json.dumps(obj, indent=2) + "\n").encode())
        if os.path.lexists(out):
            raise ValueError("output must be new")
        stage.rename(out)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--fetch", action="store_true", help="fetch missing pinned files anonymously")
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path, help="new private directory outside Git")
    args = parser.parse_args()
    os.umask(0o077)
    try:
        prepare(args.cache, args.out, args.fetch)
    except (ValueError, OSError, KeyError, HTTPException, tarfile.TarError,
            subprocess.CalledProcessError) as error:
        parser.error(str(error))
