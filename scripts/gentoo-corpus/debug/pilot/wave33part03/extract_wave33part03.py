"""Extract private, unapproved wave 33 part 03 target notice evidence."""

import argparse
import bz2
from fnmatch import fnmatchcase
import gzip
import io
import json
from pathlib import Path
import re
import sys
import tarfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
import review_notices
from pilot.part2.extract import DATASET, SOURCE, SOURCE_SUM, check_manifest, index, sha, verified
from pilot.part3.extract_part3 import excerpts

PUBLIC = "74401795299e7be1654b8dd0f72a8b41ab0f639e"
PART = "gentoo-debug/recovery-20261230/w001/part-01"
PART_SUM = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"
TARGETS = review_notices.decode((HERE / "targets.json").read_bytes())
CODE = (".c", ".cpp", ".h", ".h.in", ".h.cmake", ".y", ".vapi", ".sh", ".sh.in", ".pl", ".m4")
RESOURCES = (".ts", ".ui", ".qrc", ".qrc.in", ".rc", ".scss", ".css", ".xpm", ".gmo")


def unpack(data, root, links):
    """Read regular members by identity. Record the two hddtemp aliases without following them."""
    files, aliases, seen = {}, {}, set()
    with tarfile.open(fileobj=io.BytesIO(data)) as archive:
        for item in archive:
            name = item.name
            if (
                not (name.startswith(root + "/") or (item.isdir() and name == root))
                or not name.isprintable()
                or any(part in ("", ".", "..") for part in name.split("/"))
                or name in seen
            ):
                raise ValueError(f"unexpected or duplicate member: {name}")
            seen.add(name)
            if item.isdir():
                continue
            if item.issym() and links.get(name) == item.linkname:
                aliases[name] = item.linkname
            elif item.isfile():
                files[name] = archive.extractfile(item).read()
            else:
                raise ValueError(f"expected regular member: {name}")
    if aliases != links or any(f"{root}/{dest}" not in files for dest in aliases.values()):
        raise ValueError(f"missing alias or target in {root}")
    return files


def inputs(cpv, row, source):
    folder = "gentoo/" + re.split(r"-[0-9]", cpv, maxsplit=1)[0]
    manifest_path = folder + "/Manifest"
    raw = source(manifest_path)
    manifest = raw.decode()
    tree = {manifest_path: sha(raw)}
    aux = {}

    def checked(kind, path):
        data = source(path)
        check_manifest(manifest, kind, Path(path).name, data)
        return data

    recipe = f"{folder}/{cpv.split('/')[1]}.ebuild"
    ebuild = checked("EBUILD", recipe)
    if f'LICENSE="{row["license"]}"' not in ebuild.decode().splitlines():
        raise ValueError(f"LICENSE mismatch: {cpv}")
    tree[recipe] = sha(ebuild)
    for line in manifest.splitlines():
        kind, name = line.split()[:2]
        if kind == "AUX":
            path = f"{folder}/files/{name}"
            aux[path] = checked(kind, path)
            tree[path] = sha(aux[path])
        elif kind == "MISC" and name == "metadata.xml":
            path = f"{folder}/{name}"
            tree[path] = sha(checked(kind, path))

    files, members = {}, {}
    links = row.get("links", {})
    for path, (size, digest) in row["files"].items():
        data = checked("DIST", path)
        if len(data) != size or sha(data) != digest:
            raise ValueError(f"distfile mismatch: {path}")
        info = files[path] = {"size": size, "sha256": digest}
        if ".tar." in path:
            info["root"] = row["root"]
            if any(name.startswith(row["root"] + "/") for name in members):
                raise ValueError(f"multiple source archives: {cpv}")
            members.update(unpack(data, row["root"], links))
        else:
            # Standalone Debian diff, drive database and desktop icon.
            name = info["member"] = Path(path).stem
            if name in members:
                raise ValueError(f"duplicate supplement: {name}")
            members[name] = {".gz": gzip, ".bz2": bz2}[Path(path).suffix].decompress(data)
    hashes = {name: sha(members[name]) for name in sorted(members)}
    sums = "".join(f"{digest}  {name}\n" for name, digest in hashes.items())
    if sha(sums.encode()) != row["members_sha256"]:
        raise ValueError(f"member inventory mismatch: {cpv}")
    return members | aux, {
        "files": files, "tree": tree, "members": hashes, "links": links,
        "members_sha256": row["members_sha256"],
    }


def select(cpv, row, files, save):
    # Specific overrides precede broader patterns. Every selector must contribute.
    relative = review_notices.unique((n.removeprefix(row["root"] + "/"), n) for n in files)
    pending = set(relative)
    unique, origins, gaps = {}, [], {}
    for spec in row["members"]:
        pattern, sep, ranges = spec.partition(":")
        if sep and not ranges.strip():
            raise ValueError(f"empty line range: {spec}")
        matches = sorted(name for name in pending if fnmatchcase(name, pattern))
        if not matches:
            raise ValueError(f"missing or repeated selection: {spec}")
        for name in matches:
            pending.remove(name)
            member = relative[name]
            for suffix, body in excerpts(files[member], ranges or "all"):
                digest = sha(body)
                if digest not in unique:
                    # The reviewer displays only the basename. Keep version subdirectories visible.
                    path = f"{cpv}/{len(unique):03}-{name.replace('/', '__')}{suffix}"
                    unique[digest] = save(path, body)
                origins.append({"member": member, "lines": suffix[2:] or "all", **unique[digest]})
    for name in sorted(pending):
        if name.startswith("gentoo/") or name.endswith((".diff", ".patch")):
            gaps[relative[name]] = "Check patch or auxiliary file provenance and actual use."
        elif name.endswith(CODE):
            gaps[relative[name]] = "No file-level notice selected. Trace the source and grant."
        elif name.endswith(RESOURCES):
            gaps[relative[name]] = "Check resource attribution and generated or embedded bytes."
    for patterns, reason in row["gaps"].items():
        for pattern in patterns.split():
            matches = [path for name, path in relative.items() if fnmatchcase(name, pattern)]
            if not matches:
                raise ValueError(f"missing review input: {pattern}")
            gaps.update(dict.fromkeys(matches, reason))
    return list(unique.values()), origins, gaps


def build(cache, out, fetch=False):
    release = f"{DATASET}-sources/resolve/{SOURCE}"
    public = f"{DATASET}/resolve/{PUBLIC}/{PART}"
    sums = index(verified(cache, release, "SHA256SUMS", SOURCE_SUM, fetch))
    part = index(verified(cache / "part", public, "SHA256SUMS", PART_SUM, fetch))

    def source(name):
        return verified(cache, release, name, sums[name], fetch)

    def save(name, data):
        path = f"wave33part03/{name}"
        if not data.strip() or b"\0" in data or output.setdefault(path, data) != data:
            raise ValueError(f"empty, binary or conflicting notice: {path}")
        data.decode("utf-8")
        return {"path": path, "sha256": sha(data)}

    owners, archives, output, generic = {}, {}, {}, {}
    for cpv, row in TARGETS.items():
        if not review_notices.CPV.fullmatch(cpv):
            raise ValueError(f"invalid CPV: {cpv}")
        files, record = inputs(cpv, row, source)
        upstream, record["excerpts"], record["gaps"] = select(cpv, row, files, save)
        archives[cpv] = record
        texts = {}
        for term in row["license"].split() + row.get("additional", []):
            key = term.removesuffix("+")
            if key not in generic:
                path = f"notices/{key}.txt"
                data = source(f"gentoo/licenses/{key}")
                if path in part and verified(cache / "part", public, path, part[path], fetch) != data:
                    raise ValueError(f"pilot text mismatch: {key}")
                generic[key] = save(path, data)
            texts[key] = generic[key]
        owners[cpv] = {"license": row["license"], "upstream": upstream,
                       "texts": texts, "exceptions": row["exceptions"]}

    out.mkdir(mode=0o700, parents=True)
    for path, data in output.items():
        dest = out / "sources" / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
    evidence = {"owners": owners, "packages": {}, "archives": archives,
                "source_revision": SOURCE, "public_revision": PUBLIC, "part": PART}
    (out / "evidence.json").write_bytes((json.dumps(evidence, indent=2, sort_keys=True) + "\n").encode())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch", action="store_true", help="download missing verified inputs")
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    build(args.cache, args.out, args.fetch)
