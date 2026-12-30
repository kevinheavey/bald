"""Prepare private wave 35 part 02 notice evidence from pinned source archives."""

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import tarfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from pilot.part2.extract import DATASET, check_manifest, index, sha, verified
from pilot.part3.extract_part3 import excerpts
from review_notices import decode
from sources import BASE, REV, SUMS, Release

PUBLIC = "74401795299e7be1654b8dd0f72a8b41ab0f639e"
PART = "gentoo-debug/recovery-20261230/w001/part-01"
PART_SUM = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"
TARGETS = decode((HERE / "targets.json").read_bytes())
CODE = (
    ".c", ".cc", ".cpp", ".h", ".hpp", ".ccg", ".hg", ".c.in", ".h.in", ".h.meson",
    ".defs", ".wxg", ".ui", ".list", ".gresource.xml", ".glade", ".css.in", ".css.m4",
    ".help", ".xbm", ".js",
)


def digest_map(hashes):
    return sha(json.dumps(hashes, sort_keys=True).encode())


def pilot_index(cache, release, fetch):
    """Verify that the public pilot used this exact source snapshot and indexes."""
    root = cache / PUBLIC / PART
    url = f"{DATASET}/resolve/{PUBLIC}/{PART}"
    pilot = index(verified(root, url, "SHA256SUMS", PART_SUM, fetch))
    name = "provenance.json"
    provenance = decode(verified(root, url, name, pilot[name], fetch))
    files = ("SHA256SUMS", "configurations.parquet", "sources.parquet")
    if provenance["sources"] != REV or any(
        provenance["release_files"]["src/" + path] != release.hashes[path] for path in files
    ):
        raise ValueError("pilot and source release disagree")
    return pilot, provenance["tree"]


def fragments(data, ranges):
    """Preserve original lines or labelled text bytes inside binary members."""
    if not ranges.startswith("B"):
        yield from excerpts(data, ranges)
        return
    for spec in ranges.split():
        bounds = re.fullmatch(r"B(\d+)-(\d+)\.[A-Za-z_]+", spec)
        if not bounds:
            raise ValueError(f"invalid byte selector: {spec}")
        first, last = map(int, bounds.groups())
        if not 1 <= first <= last <= len(data):
            raise ValueError(f"invalid byte range: {spec}")
        yield "." + spec, data[first - 1:last]


def selections(archive, target):
    """Read regular members once. Bind the whole inventory and the selected subset."""
    root = target["root"]
    files = {}
    seen = set()
    for entry in archive:
        path = Path(entry.name)
        if (not path.parts or path.parts[0] != root or ".." in path.parts or "\\" in entry.name
                or path.as_posix() != entry.name or not entry.name.isprintable()):
            raise ValueError(f"unexpected member path: {entry.name!r}")
        if entry.name in seen:
            raise ValueError(f"duplicate member: {entry.name}")
        seen.add(entry.name)
        if entry.isdir():
            continue
        if not entry.isfile() or len(path.parts) == 1:
            raise ValueError(f"expected regular member: {entry.name}")
        files[path.relative_to(root).as_posix()] = archive.extractfile(entry).read()

    spans = {}
    for ranges, names in target["ranges"].items():
        for name in names.split():
            if name not in files or name in spans or not ranges.strip():
                raise ValueError(f"missing or duplicate selection: {name}")
            spans[name] = ranges

    # GogglesMM repeats two fixed banner layouts across hundreds of files.
    # The longer, shorter and multi-passage notices are explicit above.
    for end, prefixes in target.get("banners", {}).items():
        directories = tuple(prefixes.split())
        for name, data in files.items():
            if (name in spans or not name.startswith(directories)
                    or not name.endswith((".cpp", ".h")) or not data.startswith(b"/*")):
                continue
            header, close, _ = data.partition(b"*/")
            if not close or b"Copyright" not in header or len(header.splitlines()) != int(end):
                raise ValueError(f"unexpected banner: {name}")
            spans[name] = f"1-{end}"

    hashes = {name: sha(data) for name, data in sorted(files.items())}
    selected = {name: hashes[name] for name in spans}
    if digest_map(hashes) != target["inventory_sha256"]:
        raise ValueError(f"inventory hash mismatch: {root}")
    if digest_map(selected) != target["members_sha256"]:
        raise ValueError(f"member hash mismatch: {root}")
    other = {name: digest for name, digest in hashes.items() if name not in spans}
    return files, spans, selected, other


def inputs(release, cpv, target):
    """Check all indexed USE variants, the literal recipe and its Gentoo Manifest."""
    path = target["file"]
    folder = "gentoo/" + re.split(r"-[0-9]", cpv, maxsplit=1)[0]
    ebuild = f"{folder}/{cpv.split('/')[1]}.ebuild"
    configs = release.configs[cpv]
    uses = sorted(row["use"] for row in configs)
    if uses != target["uses"] or any(
        row["ebuild"] != ebuild or row["base_recipe"] or row["files"] != [path]
        or row["ebuild_sha256"] != release.hashes[ebuild] for row in configs
    ):
        raise ValueError(f"unexpected configurations: {cpv}")
    row = release.sources[cpv, path]
    if (any(row[k] != target[k] for k in ("license", "size", "sha256"))
            or [name for owner, name in release.sources if owner == cpv] != [path]):
        raise ValueError(f"unexpected source row: {cpv}")

    manifest = f"{folder}/Manifest"
    text = release.get(manifest).read_text()
    metadata = f"{folder}/metadata.xml"
    aux = {f"{folder}/files/{name}": spans for name, spans in target["patches"].items()}
    if set(release.recipe_files[folder]) != {manifest, metadata, *aux}:
        raise ValueError(f"unexpected recipe files: {cpv}")

    tree = {manifest: release.hashes[manifest]}

    def checked(kind, name):
        data = release.get(name).read_bytes()
        check_manifest(text, kind, Path(name).name, data)
        tree[name] = release.hashes[name]
        return data

    recipe = checked("EBUILD", ebuild)
    assignments = re.findall(rb"(?m)^[ \t]*(?:export[ \t]+)?LICENSE\+?=.*$", recipe)
    if assignments != [f'LICENSE="{target["license"]}"'.encode()]:
        raise ValueError(f"unexpected LICENSE: {cpv}")
    checked("MISC", metadata)
    passages = {ebuild: (recipe, "1-2")}
    for name, spans in aux.items():
        data = checked("AUX", name)
        if spans:
            passages[name] = data, spans
    # Manually traced for the pinned EAPIs. Never evaluate ebuilds or eclasses.
    eclasses = {}
    for ranges, names in target["eclasses"].items():
        for name in names.split():
            if name in eclasses:
                raise ValueError(f"duplicate eclass: {name}")
            eclasses[name] = ranges
    inherited = re.findall(rb"(?m)^inherit (.+)$", recipe)
    if len(inherited) != 1 or not set(inherited[0].decode().split()) <= eclasses.keys():
        raise ValueError(f"unexpected inherit: {cpv}")
    for name, ranges in sorted(eclasses.items()):
        eclass = f"gentoo/eclass/{name}.eclass"
        passages[eclass] = release.get(eclass).read_bytes(), ranges
        tree[eclass] = release.hashes[eclass]
    archive = release.get(path, row["sha256"], row["size"])
    check_manifest(text, "DIST", archive.name, archive.read_bytes())
    return archive, tree, passages, uses


def prepare(cache, out, fetch=False):
    if out.exists() or out.is_symlink():
        raise FileExistsError(f"output must be new: {out}")
    release = Release(cache, offline=not fetch)
    pilot, tree_revision = pilot_index(cache, release, fetch)
    owners, audit, output = {}, {}, {}

    def save(name, data):
        path = "wave35part02/" + name
        if (not data.strip() or b"\0" in data or len(data) > 16 << 20
                or ".." in Path(path).parts or not path.isprintable()):
            raise ValueError(f"invalid notice: {path}")
        if output.setdefault(path, data) != data:
            raise ValueError(f"conflicting notice: {path}")
        return {"path": path, "sha256": sha(data)}

    for cpv, target in TARGETS.items():
        archive, tree, gentoo, uses = inputs(release, cpv, target)
        with tarfile.open(archive) as source:
            files, spans, selected, other = selections(source, target)

        upstream = []
        passages = {}

        def add(name, data, ranges):
            # The reviewer prints only basenames. Keep each file's origin visible.
            parts = {}
            for suffix, content in fragments(data, ranges):
                span = suffix.removeprefix(".").removeprefix("L") or "all"
                if span in parts:
                    raise ValueError(f"duplicate range: {name} {span}")
                item = save(name.replace("/", "__") + suffix, content)
                upstream.append(item)
                parts[span] = item["sha256"]
            passages[name] = parts

        for name in sorted(spans):
            add(target["root"] + "/" + name, files[name], spans[name])
        for name, (data, ranges) in gentoo.items():
            add(name, data, ranges)

        if digest_map(passages) != target["excerpts_sha256"]:
            raise ValueError(f"excerpt hash mismatch: {cpv}")

        expression = target["license"]
        texts = {}
        for token in expression.split() + target["additional_texts"]:
            key = token.removesuffix("+")
            name = "gentoo/licenses/" + key
            text = release.get(name).read_bytes()
            shared = pilot.get(f"notices/{key}.txt")
            if shared is not None and sha(text) != shared:
                raise ValueError(f"public pilot text mismatch: {key}")
            texts[key] = save(name, text)
        owners[cpv] = dict(license=expression, upstream=upstream, texts=texts,
                           exceptions=target["exceptions"])
        audit[cpv] = dict(
            public=PUBLIC, part=PART, part_sum=PART_SUM, tree_revision=tree_revision,
            revision=REV, sums=SUMS, archive=target["file"], url=BASE + target["file"],
            size=target["size"], sha256=target["sha256"], uses=uses, tree=tree,
            members=selected, other_members=other, excerpts=passages,
            unselected=[name for name in other if name.endswith(CODE)],
        )

    evidence = {"owners": owners, "packages": {}}
    out.mkdir(mode=0o700, parents=True)
    for name, data in output.items():
        dest = out / "sources" / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
    for name, value in (("members.json", audit), ("owners.json", evidence)):
        (out / name).write_bytes((json.dumps(value, indent=2, sort_keys=True) + "\n").encode())
    return evidence


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--fetch", action="store_true", help="download missing pinned inputs")
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path, help="new private directory")
    args = parser.parse_args()
    try:
        prepare(args.cache, args.out, args.fetch)
    except (OSError, ValueError, KeyError, tarfile.TarError, subprocess.CalledProcessError) as exc:
        parser.error(str(exc))
