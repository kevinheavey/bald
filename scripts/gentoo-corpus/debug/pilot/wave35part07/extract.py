"""Prepare private wave 35 part 07 source and attribution evidence."""

import argparse
import json
from pathlib import Path
import re
import sys
import tarfile
import xml.etree.ElementTree as ET

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from pilot.part2.extract import DATASET, check_manifest, index, sha, verified
from pilot.part3.extract_part3 import excerpts
from pilot.wave30part3.extract_wave30part3 import COMMENT, PART, PART_SUM, PUBLIC
from review_notices import decode, unique
import sources

TARGETS = decode((HERE / "targets.json").read_bytes())
CODE = (".c", ".h", ".cc", ".hh", ".cpp", ".h.in", ".inc", ".mm")
CREDIT = rb"copyright|\(c\)|\xc2\xa9|authors?\s*:|@author|written by"
TERMS = rb"licen[cs]e|\b[al]?gpl(?:v\d)?\b|public domain|redistribut|permission (?:is|to) "
HEADER = re.compile(CREDIT + b"|" + TERMS, re.I)


def pin(mapping):
    return sha(json.dumps(mapping, sort_keys=True).encode())


def header(data):
    """First marked comment block starting within the first fifteen lines."""
    for block in COMMENT.finditer(data):
        start = 1 + data.count(b"\n", 0, block.start())
        if start > 15:
            break
        text = block[0].rstrip()
        if HEADER.search(text):
            end = start + text.count(b"\n")
            return f"{start}-{end}"
    return ""


def members(archive, root):
    """The Ice skin has no common top directory. Never unpack any paths."""
    prefix = root + "/" if root else ""
    files, seen = {}, set()
    for entry in archive:
        full = entry.name
        if (not (full.startswith(prefix) or (entry.isdir() and full == root))
                or not full.isprintable() or "\\" in full or full in seen
                or any(part in ("", ".", "..") for part in full.split("/"))):
            raise ValueError(f"unexpected or duplicate member: {full}")
        seen.add(full)
        if entry.isdir():
            continue
        if not entry.isfile():
            raise ValueError(f"expected regular member: {full}")
        files[full.removeprefix(prefix)] = archive.extractfile(entry).read()
    return files


def selections(path, spec, record):
    with tarfile.open(path, mode="r|*") as archive:
        files = members(archive, spec["root"])
    hashes = {name: sha(data) for name, data in sorted(files.items())}
    if pin(hashes) != spec["members_sha256"]:
        raise ValueError(f"member hash mismatch: {path.name}")

    overrides = unique((name, spans) for spans, names in spec["ranges"].items()
                       for name in names.split())
    selected, resources = {}, {}
    unselected, no_terms, no_credit = [], [], []
    for name in hashes:
        data = files[name]
        if name.endswith(".qrc"):
            refs = [str(Path(name).parent / node.text) for node in ET.fromstring(data).iter("file")]
            if not refs or set(refs) - hashes.keys():
                raise ValueError(f"unresolved Qt resources: {name}")
            resources[name] = refs

        code = name.endswith(CODE)
        spans = overrides.pop(name, None)
        if spans is None:
            spans = header(data) if code else ""
            if not spans:
                if code:
                    unselected.append(name)
                continue
        if not spans.strip():
            raise ValueError(f"empty selection: {name}")
        # The reviewer shows only basenames. Keep directory context even for README.
        label = (spec["root"] or path.name) + "__" + name.replace("/", "__")
        parts = list(excerpts(data, spans))
        selected[name] = unique(
            (suffix.removeprefix(".L") or "all", record(label + suffix, part))
            for suffix, part in parts
        )
        if code:
            notice = b"\n".join(part for _, part in parts)
            if not re.search(TERMS, notice, re.I):
                no_terms.append(name)
            if not re.search(CREDIT, notice, re.I):
                no_credit.append(name)
    if overrides:
        raise ValueError(f"missing selected members: {sorted(overrides)}")
    if pin(selected) != spec["excerpts_sha256"]:
        raise ValueError(f"excerpt hash mismatch: {path.name}")
    return dict(root=spec["root"], sha256=spec["sha256"], size=spec["size"],
                members=hashes, excerpts=selected, unselected=unselected,
                no_terms=no_terms, no_credit=no_credit, qt_resources=resources)


def build_inputs(release, recipe, ebuild):
    """Follow literal inherits and the two applicable conditional imports on EAPI 8."""
    lines = ebuild.decode().splitlines()
    if "EAPI=8" not in lines:
        raise ValueError(f"unexpected EAPI: {recipe}")
    yield recipe, ebuild, "1-2"
    inherit, = [line for line in lines if line.startswith("inherit ")]
    pending = inherit.split()[1:]
    seen = set()
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        path = f"gentoo/eclass/{name}.eclass"
        data = release.get(path).read_bytes()
        lines = data.decode().splitlines()
        # Keep the header including any @AUTHOR block.
        end = next(i for i, line in enumerate(lines) if line.startswith("# @SUPPORTED_EAPIS:"))
        yield path, data, f"1-{end}"
        for line in lines:
            if line.startswith("inherit "):
                pending.extend(line.split()[1:])
        # meson:45 (!= 7) and python-utils-r1:30 (7|8). Skip the EAPI 7 dosym branch.
        if name == "meson":
            pending.append("rust-toolchain")
        if name == "python-utils-r1":
            pending.append("eapi9-pipestatus")


def package(release, cpv, target, record):
    configs = release.configs.get(cpv)
    archives = target["archives"]
    indexed = {name for owner, name in release.sources if owner == cpv}
    if not configs or indexed != archives.keys() or any(
        sorted(row["files"]) != sorted(archives) or row["base_recipe"] for row in configs
    ):
        raise ValueError(f"unexpected source configuration: {cpv}")
    folder = "gentoo/" + re.split(r"-[0-9]", cpv, maxsplit=1)[0]
    recipe = f"{folder}/{cpv.split('/')[1]}.ebuild"
    if any(row["ebuild"] != recipe or row["ebuild_sha256"] != release.hashes[recipe]
           for row in configs):
        raise ValueError(f"unexpected ebuild: {cpv}")

    manifest_path = folder + "/Manifest"
    manifest = release.get(manifest_path).read_text()
    tree = {manifest_path: release.hashes[manifest_path]}
    ebuild = release.get(recipe).read_bytes()
    check_manifest(manifest, "EBUILD", Path(recipe).name, ebuild)
    expression = target["license"]
    lines = ebuild.decode().splitlines()
    if [line for line in lines if line.startswith("LICENSE=")] != [f'LICENSE="{expression}"']:
        raise ValueError(f"unexpected LICENSE: {cpv}")
    metadata = folder + "/metadata.xml"
    check_manifest(manifest, "MISC", "metadata.xml", release.get(metadata).read_bytes())
    if set(release.recipe_files[folder]) != {manifest_path, metadata}:
        raise ValueError(f"unexpected Gentoo package files: {cpv}")
    tree[metadata] = release.hashes[metadata]

    build = {}
    for name, data, span in build_inputs(release, recipe, ebuild):
        tree[name] = sha(data)
        suffix, part = next(excerpts(data, span))
        build[name] = {span: record("gentoo__" + Path(name).name + suffix, part)}

    audit = {}
    for name, spec in archives.items():
        row = release.sources[cpv, name]
        if (row["license"] != expression or row["sha256"] != spec["sha256"]
                or row["size"] != spec["size"]):
            raise ValueError(f"unexpected source row: {cpv} {name}")
        path = release.get(name, row["sha256"], row["size"])
        check_manifest(manifest, "DIST", path.name, path.read_bytes())
        audit[name] = dict(url=sources.BASE + name, **selections(path, spec, record))
    return dict(configurations=configs, license=expression, tree=tree,
                build_excerpts=build, archives=audit)


def prepare(cache, out, fetch=False):
    if out.exists():
        raise ValueError("OUT must be new")
    release = sources.Release(cache, offline=not fetch)
    pilot = cache / PUBLIC / PART
    url = f"{DATASET}/resolve/{PUBLIC}/{PART}"
    sums = index(verified(pilot, url, "SHA256SUMS", PART_SUM, fetch))
    pins = dict(source_revision=sources.REV, source_manifest_sha256=sources.SUMS,
                configurations_sha256=release.hashes["configurations.parquet"],
                sources_sha256=release.hashes["sources.parquet"],
                public_revision=PUBLIC, part=PART, part_manifest_sha256=PART_SUM)
    files, owners, audit = {}, {}, {}

    def save(name, data):
        if (not data.strip() or b"\0" in data or len(data) > 16 << 20
                or Path(name).is_absolute() or ".." in Path(name).parts
                or files.setdefault(name, data) != data):
            raise ValueError(f"invalid or conflicting evidence: {name}")
        return {"path": "wave35part07/" + name, "sha256": sha(data)}

    for cpv, target in TARGETS.items():
        upstream = {}

        def record(name, data):
            digest = sha(data)
            if digest not in upstream:
                upstream[digest] = save(f"{cpv}/{name}", data)
            return digest

        audit[cpv] = dict(pins=pins, **package(release, cpv, target, record))
        texts = {}
        for token in target["license"].split() + target["additional_texts"]:
            key = re.sub(r"(?<=\d)\+$", "", token)
            name = "gentoo/licenses/" + key
            data = release.get(name).read_bytes()
            notice = f"notices/{key}.txt"
            if notice in sums and verified(pilot, url, notice, sums[notice], fetch) != data:
                raise ValueError(f"pilot text mismatch: {key}")
            texts[key] = save(name, data)
        owners[cpv] = dict(license=target["license"], upstream=list(upstream.values()),
                           texts=texts, exceptions=target["exceptions"])

    out.mkdir(parents=True, mode=0o700)
    for name, data in files.items():
        dest = out / "sources" / "wave35part07" / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
    evidence = {"owners": owners, "packages": {}}
    for name, value in [("owners.json", evidence), ("members.json", audit)]:
        (out / name).write_bytes((json.dumps(value, indent=2) + "\n").encode())
    return evidence


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--fetch", action="store_true", help="fetch missing pinned inputs")
    args = parser.parse_args()
    prepare(args.cache, args.out, args.fetch)
