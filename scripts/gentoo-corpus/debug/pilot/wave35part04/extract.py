#!/usr/bin/env python3
# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow>=17"]
# ///
"""Prepare private Wave 35 part 04 owner notices from verified Gentoo sources."""

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import tarfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from pilot.part2.extract import DATASET, check_manifest, index, sha, verified
from pilot.part3.extract_part3 import excerpts as line_excerpts
from review_notices import decode, unique
from sources import BASE, REV, Release

PUBLIC = "74401795299e7be1654b8dd0f72a8b41ab0f639e"
PART = "gentoo-debug/recovery-20261230/w001/part-01"
PART_SUM = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"
TARGETS = decode(Path(__file__).with_name("targets.json").read_bytes())
CODE = (".c", ".cc", ".cpp", ".h", ".h.in", ".m", ".xpm", ".enc")


def pilot(cache, release, fetch):
    """Check the pilot's source pins without importing its capture decisions."""
    root = cache / PUBLIC / PART
    url = f"{DATASET}/resolve/{PUBLIC}/{PART}"
    sums = index(verified(root, url, "SHA256SUMS", PART_SUM, fetch))
    name = "provenance.json"
    pins = decode(verified(root, url, name, sums[name], fetch))
    if pins["sources"] != REV or any(
        pins["release_files"]["src/" + path] != release.hashes[path]
        for path in ("SHA256SUMS", "configurations.parquet", "sources.parquet")
    ):
        raise ValueError("pilot source pin mismatch")
    return sums


def excerpts(data, ranges):
    """Preserve original line endings or a named, uncompressed PNG text value."""
    if not ranges.startswith("png:"):
        yield from line_excerpts(data, ranges)
        return
    # Three Grisbi icons carry credits in tEXt chunks. Their full member
    # hashes have already been checked. Read only the named text fields.
    if not data.startswith(b"\x89PNG\r\n\x1a\n"):
        raise ValueError("expected PNG")
    fields = []
    pos = 8
    while pos < len(data):
        end = pos + 8 + int.from_bytes(data[pos:pos + 4], "big")
        if end + 4 > len(data):
            raise ValueError("truncated PNG chunk")
        if data[pos + 4:pos + 8] == b"tEXt":
            key, value = data[pos + 8:end].split(b"\0", 1)
            fields.append((key.decode("latin-1"), value))
        pos = end + 4
    values = unique(fields)
    for field in ranges.split():
        key = field.removeprefix("png:")
        yield ".tEXt." + key, values[key]


def selections(archive, target):
    """Hash every regular member in archive order. Never resolve archive links."""
    spans = unique(
        (name, ranges) for ranges, names in target["ranges"].items() for name in names.split()
    )
    root = target["root"]
    seen, links, hashes, contents = set(), {}, {}, {}
    for entry in archive:
        if entry.name == root and entry.isdir():
            continue
        name = entry.name.removeprefix(root + "/")
        if (name == entry.name or not name.isprintable() or "\\" in name
                or any(p in ("", ".", "..") for p in name.split("/"))):
            raise ValueError(f"unexpected member path: {entry.name}")
        if name in seen:
            raise ValueError(f"duplicate member: {name}")
        seen.add(name)
        if entry.issym():
            links[name] = entry.linkname
        elif entry.isfile():
            data = archive.extractfile(entry).read()
            hashes[name] = sha(data)
            if name in spans:
                contents[name] = data
        elif not entry.isdir():
            raise ValueError(f"unexpected member type: {name}")

    if missing := spans.keys() - contents.keys():
        raise ValueError(f"expected regular members: {sorted(missing)}")
    if links != target.get("links", {}):
        raise ValueError(f"unexpected symlinks in {root}")
    selected = {name: hashes[name] for name in spans}
    for pin, mapping in (("members_sha256", selected), ("inventory_sha256", hashes)):
        if sha(json.dumps(mapping, sort_keys=True).encode()) != target[pin]:
            raise ValueError(f"{root}: member hash mismatch ({pin})")

    other = {name: digest for name, digest in hashes.items() if name not in spans}
    audit = dict(root=root, members=selected, other_members=other, links=links,
                 unselected=sorted(n for n in other if n.endswith(CODE)))
    return audit, [(root, name, contents[name], span) for name, span in spans.items()]


def recipe(release, cpv, target):
    """Match every indexed configuration and check the Gentoo package directory."""
    name = target["archive"]
    source = release.sources.get((cpv, name))
    if not source or any(source[k] != target[k] for k in ("license", "size", "sha256")):
        raise ValueError(f"{cpv}: unexpected source row")
    folder = "gentoo/" + re.split(r"-[0-9]", cpv, maxsplit=1)[0]
    recipe_name = cpv.split("/")[1] + ".ebuild"
    ebuild = f"{folder}/{recipe_name}"
    configs = sorted(release.configs[cpv], key=lambda c: c["use"])
    if not configs or [c["use"] for c in configs] != target["use"] or any(
        c["base_recipe"] or c["files"] != [name] or c["ebuild"] != ebuild
        or c["ebuild_sha256"] != release.hashes[ebuild] for c in configs
    ):
        raise ValueError(f"{cpv}: unexpected configuration")

    path = release.get(name, source["sha256"], source["size"])
    files = {key: release.get(key).read_bytes()
             for key in [ebuild, *release.recipe_files[folder]]}
    assignments = re.findall(rb"(?m)^[ \t]*(?:export[ \t]+)?LICENSE\+?=.*", files[ebuild])
    if assignments != [f'LICENSE="{target["license"]}"'.encode()]:
        raise ValueError(f"{cpv}: unexpected ebuild LICENSE")
    manifest = files[folder + "/Manifest"].decode()
    check_manifest(manifest, "DIST", path.name, path.read_bytes())
    check_manifest(manifest, "EBUILD", recipe_name, files[ebuild])
    check_manifest(manifest, "MISC", "metadata.xml", files[folder + "/metadata.xml"])
    aux = folder + "/files/"
    for key, data in files.items():
        if key.startswith(aux):
            check_manifest(manifest, "AUX", key.removeprefix(aux), data)

    # These five ebuilds name patches literally with P or PN. Keep the
    # older sane-airscan patches in the audit only.
    package = re.sub(r"-r\d+$", "", recipe_name.removesuffix(".ebuild"))
    patches = re.findall(r'\$\{FILESDIR\}"?/([^\s"]+\.patch)', files[ebuild].decode())
    patches = [p.replace("${P}", package).replace("${PN}", Path(folder).name) for p in patches]
    if patches != list(target["patches"]) or any(aux + p not in files for p in patches):
        raise ValueError(f"{cpv}: patch list mismatch")

    spans = {ebuild: "1-2"}
    spans.update({aux + p: span for p, span in target["patches"].items() if span is not None})
    for ec in target["eclasses"].split():
        key = f"gentoo/eclass/{ec}.eclass"
        files[key] = release.get(key).read_bytes()
        # The pinned eclasses put credits before their supported EAPI list.
        header, marker, _ = files[key].partition(b"\n# @SUPPORTED_EAPIS:")
        if not marker:
            raise ValueError(f"missing eclass header: {key}")
        spans[key] = f"1-{len(header.splitlines())}"

    audit = dict(archive=name, url=BASE + name, size=source["size"], sha256=source["sha256"],
                 use=configs[0]["use"], configurations=configs, patches=[aux + p for p in patches],
                 tree={key: sha(data) for key, data in files.items()})
    return path, audit, [("gentoo", key.removeprefix("gentoo/"), files[key], span)
                         for key, span in spans.items()]


def prepare(cache, out, fetch=False):
    if out.exists():
        raise FileExistsError(f"output directory must be new: {out}")
    release = Release(cache, offline=not fetch)
    sums = pilot(cache, release, fetch)
    for problem in release.rows("problems.parquet"):
        if problem["cpv"] in TARGETS:
            raise ValueError(f"source release problem: {problem}")

    owners, audit, files = {}, {}, {}

    def save(name, data):
        path = Path(name)
        if (not name.isprintable() or path.is_absolute() or ".." in path.parts
                or path.as_posix() != name or not data.strip() or b"\0" in data or len(data) > 16 << 20):
            raise ValueError(f"invalid notice: {name}")
        if files.setdefault(name, data) != data:
            raise ValueError(f"conflicting notice: {name}")
        return {"path": "wave35part04/" + name, "sha256": sha(data)}

    for cpv, target in TARGETS.items():
        path, record, gentoo = recipe(release, cpv, target)
        with tarfile.open(path, "r|*") as archive:
            members, selected = selections(archive, target)
        audit[cpv] = {**record, **members}
        upstream = []
        for root, name, data, ranges in selected + gentoo:
            # review_notices retains only basenames. Keep the originating directory visible.
            prefix = root + "/" + name.replace("/", "__")
            pieces = unique(excerpts(data, ranges))
            if not pieces:
                raise ValueError(f"empty range for {name}")
            for suffix, content in pieces.items():
                upstream.append(save(prefix + suffix, content))

        expression = target["license"]
        texts = {}
        for token in [expression.removesuffix("+"), *target["additional_texts"]]:
            key = "gentoo/licenses/" + token
            # A text shared with the pilot must match both manifests.
            text = release.get(key, sums.get(f"notices/{token}.txt")).read_bytes()
            texts[token] = save(key, text)
        owners[cpv] = dict(license=expression, upstream=upstream, texts=texts,
                           exceptions=target["exceptions"])

    out.mkdir(mode=0o700, parents=True)
    for name, data in files.items():
        dest = out / "sources" / "wave35part04" / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
    evidence = {"owners": owners, "packages": {}}
    for name, value in (("members.json", audit), ("owners.json", evidence)):
        (out / name).write_bytes((json.dumps(value, indent=2) + "\n").encode())
    return evidence


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch", action="store_true", help="download missing public cache entries")
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path, help="new private directory outside Git")
    args = parser.parse_args()
    try:
        prepare(args.cache, args.out, args.fetch)
    except (OSError, ValueError, KeyError, tarfile.TarError, subprocess.CalledProcessError) as exc:
        parser.error(str(exc))
