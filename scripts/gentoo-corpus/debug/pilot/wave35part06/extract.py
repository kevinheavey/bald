"""Prepare private Wave 35 part 06 notice evidence from pinned Gentoo sources."""

import argparse
import io
import json
from pathlib import Path
import re
import sys
import tarfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from pilot.part2.extract import DATASET, SOURCE, SOURCE_SUM, check_manifest, index, sha, verified
from pilot.part3.extract_part3 import excerpts
from review_notices import decode, unique
from sources import REV, SUMS, Release

PUBLIC = "74401795299e7be1654b8dd0f72a8b41ab0f639e"
PART = "gentoo-debug/recovery-20261230/w001/part-01"
PART_SUM = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"
TARGETS = decode(Path(__file__).with_name("targets.json").read_bytes())
CODE = (".c", ".cc", ".cpp", ".cxx", ".h", ".hpp", ".h.in", ".h.cmake",
        ".iface", ".lex", ".mm", ".xpm")
# Keep the eclass GPL headers and any separate author blocks.
AUTHORS = {
    "cmake": "8-12", "gnuconfig": "7-8", "multiprocessing": "7-9",
    "ninja-utils": "7-9", "strip-linguas": "7-8", "xdg": "7-8", "xdg-utils": "8-9",
}
AUX = {
    "gimp-2.0.m4": "1-3",
    "gtk-2.0.m4": "1-2",
    "sane-frontends-1.0.14-c99.patch": "1-2",
    "volumeicon-0.5.1-fix-libnotify.patch": "1-4",
}


def pilot(cache, fetch, texts):
    """Cross-check shared license texts without importing any pilot decisions."""
    path = cache / PUBLIC / PART
    url = f"{DATASET}/resolve/{PUBLIC}/{PART}"
    sums = index(verified(path, url, "SHA256SUMS", PART_SUM, fetch))
    for name in ("recipes.json", "base-recipes.json"):
        rows = decode(verified(path, url, name, sums[name], fetch))
        if TARGETS.keys() & {r["cpv"] for r in rows}:
            raise ValueError(f"unexpected pilot overlap in {name}")
    for token, data in texts.items():
        name = f"notices/{token}.txt"
        if name in sums and verified(path, url, name, sums[name], fetch) != data:
            raise ValueError(f"pilot text mismatch for {token}")


def selections(archive, target):
    """Hash complete regular members in archive order before slicing any bytes."""
    spans = unique((name, ranges) for ranges, names in target["ranges"].items()
                   for name in names.split())
    for name, keys in target.get("png_text", {}).items():
        if name in spans:
            raise ValueError(f"duplicate selection {name}")
        spans[name] = keys
    root = target["root"]
    seen, hashes, contents = set(), {}, {}
    for entry in archive:
        path = entry.name
        if (not path.isprintable() or "\\" in path or path.split("/")[0] != root
                or any(p in ("", ".", "..") for p in path.split("/"))):
            raise ValueError(f"unexpected member path {path!r}")
        if path in seen:
            raise ValueError(f"duplicate member {path}")
        seen.add(path)
        if entry.isdir():
            continue
        if not entry.isfile() or path == root:
            raise ValueError(f"expected regular member {path}")
        name = path[len(root) + 1:]
        data = archive.extractfile(entry).read()
        hashes[name] = sha(data)
        if name in spans:
            contents[name] = data
    if spans.keys() != contents.keys():
        raise ValueError(f"missing regular members: {sorted(spans.keys() - contents.keys())}")
    selected = {n: hashes[n] for n in spans}
    for key, rows in (("members_sha256", selected), ("inventory_sha256", hashes)):
        if sha(json.dumps(rows, sort_keys=True).encode()) != target[key]:
            raise ValueError(f"{root} {key} hash mismatch")
    other = {n: h for n, h in hashes.items() if n not in spans}
    return selected, other, contents, spans


def chunks(data, ranges):
    """Keep original line endings, or the exact value bytes of PNG tEXt fields."""
    if isinstance(ranges, str):
        if not ranges.strip():
            raise ValueError("missing line selection")
        yield from excerpts(data, ranges)
        return
    if not data.startswith(b"\x89PNG\r\n\x1a\n") or not ranges:
        raise ValueError("invalid PNG selection")
    pos = 8
    fields = {}
    while pos < len(data):
        end = pos + 8 + int.from_bytes(data[pos:pos + 4], "big")
        if end + 4 > len(data):
            raise ValueError("truncated PNG chunk")
        if data[pos + 4:pos + 8] == b"tEXt":
            key, value = data[pos + 8:end].split(b"\0", 1)
            name = key.decode("latin-1")
            if name in fields:
                raise ValueError(f"duplicate PNG key {name}")
            fields[name] = value
        pos = end + 4
    for name in ranges:
        if name not in fields:
            raise ValueError(f"missing PNG key {name}")
        yield ".tEXt-" + name, fields[name]


def recipe(release, cpv, target):
    """Bind every indexed USE row, package file and unconditional inherit."""
    configs = release.configs[cpv]
    dist = target["archive"]
    if (sorted(c["use"] for c in configs) != target["uses"]
            or any(c["base_recipe"] or c["cpv"] != cpv or c["files"] != [dist] for c in configs)):
        raise ValueError(f"unexpected configurations for {cpv}")
    expected = dict(cpv=cpv, file=dist, size=target["size"], sha256=target["sha256"],
                    license=target["license"])
    if [row for (owner, _), row in release.sources.items() if owner == cpv] != [expected]:
        raise ValueError(f"unexpected source row for {cpv}")

    folder = "gentoo/" + re.split(r"-[0-9]", cpv, maxsplit=1)[0]
    ebuild = folder + "/" + cpv.split("/")[1] + ".ebuild"
    digest = target["ebuild_sha256"]
    if {(c["ebuild"], c["ebuild_sha256"]) for c in configs} != {(ebuild, digest)}:
        raise ValueError(f"unexpected ebuild for {cpv}")
    script = release.get(ebuild, digest).read_bytes()
    assignments = re.findall(r"(?m)^[ \t]*(?:export[ \t]+)?LICENSE\+?=.*$", script.decode())
    if assignments != [f'LICENSE="{target["license"]}"']:
        raise ValueError(f"unexpected LICENSE for {cpv}")

    tree = {ebuild: script}
    ranges = {ebuild: "1-2"}
    for path in release.recipe_files[folder]:
        tree[path] = release.get(path).read_bytes()
    manifest = tree[folder + "/Manifest"].decode()
    check_manifest(manifest, "EBUILD", Path(ebuild).name, script)
    check_manifest(manifest, "MISC", "metadata.xml", tree[folder + "/metadata.xml"])
    for path, data in tree.items():
        if path.startswith(folder + "/files/"):
            name = path.removeprefix(folder + "/files/")
            check_manifest(manifest, "AUX", name, data)
            if name in AUX:
                ranges[path] = AUX[name]
    archive = release.get(dist, target["sha256"], target["size"]).read_bytes()
    check_manifest(manifest, "DIST", Path(dist).name, archive)

    # The other Geany inherit lines apply only to live or prerelease versions.
    def inherits(data):
        return {n for line in data.decode().splitlines() if line.startswith("inherit ")
                for n in line.split()[1:]}

    pending = inherits(script)
    while pending:
        name = pending.pop()
        path = f"gentoo/eclass/{name}.eclass"
        if path not in tree:
            tree[path] = release.get(path).read_bytes()
            ranges[path] = "1-2" + (" " + AUTHORS[name] if name in AUTHORS else "")
            pending.update(inherits(tree[path]))
    return archive, tree, ranges


def prepare(cache, out, fetch=False):
    if out.exists():
        raise FileExistsError(out)
    if (REV, SUMS) != (SOURCE, SOURCE_SUM):
        raise ValueError("unexpected sources.py release")
    release = Release(cache, offline=not fetch)
    owners, audit, files, texts = {}, {}, {}, {}

    def save(name, data):
        path = "wave35part06/" + name
        if (not path.isprintable() or ".." in Path(path).parts or not data.strip()
                or b"\0" in data or len(data) > 16 << 20):
            raise ValueError(f"invalid attachment {path}")
        if files.setdefault(path, data) != data:
            raise ValueError(f"conflicting attachment {path}")
        return {"path": path, "sha256": sha(data)}

    for cpv, target in TARGETS.items():
        archive, tree, gentoo = recipe(release, cpv, target)
        with tarfile.open(fileobj=io.BytesIO(archive)) as tar:
            selected, other, contents, spans = selections(tar, target)

        # review_notices retains only basenames. Keep directory identities in them.
        upstream = []
        root = target["root"]
        for data, selectors in ((contents, spans), (tree, gentoo)):
            for name, ranges in sorted(selectors.items()):
                for suffix, chunk in chunks(data[name], ranges):
                    label = name.replace("/", "__") + suffix
                    upstream.append(save(root + "/" + label, chunk))
        unique((item["path"], item) for item in upstream)

        terms = {}
        tokens = [term.removesuffix("+") for term in target["license"].split()]
        for token in tokens + target["additional_texts"]:
            path = "gentoo/licenses/" + token
            if token not in texts:
                texts[token] = release.get(path).read_bytes()
            terms[token] = save(path, texts[token])
        owners[cpv] = dict(license=target["license"], upstream=upstream, texts=terms,
                           exceptions=target["exceptions"])
        # Preserve the single-USE field for wave32 readers and expose both crwx rows.
        default_use, = (u for u in target["uses"] if "test" not in u.split())
        audit[cpv] = dict(
            revision=REV, sums=SUMS, public=PUBLIC, part=PART, part_sum=PART_SUM,
            archive=target["archive"], size=len(archive), sha256=sha(archive),
            root=root, use=default_use, uses=target["uses"],
            tree={name: sha(tree[name]) for name in sorted(tree)}, gentoo_ranges=gentoo,
            members=selected, ranges=spans, other_members=other,
            unselected=sorted(name for name in other if name.endswith(CODE)),
        )

    pilot(cache, fetch, texts)
    evidence = {"owners": owners, "packages": {}}
    out.mkdir(parents=True, mode=0o700)
    for name, data in files.items():
        path = out / "sources" / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    for name, value in (("owners.json", evidence), ("members.json", audit)):
        (out / name).write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    return evidence


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch", action="store_true", help="fetch missing pinned files")
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path, help="new private directory outside Git")
    args = parser.parse_args()
    prepare(args.cache, args.out, args.fetch)
