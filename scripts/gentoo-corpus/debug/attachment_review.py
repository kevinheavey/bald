#!/usr/bin/env python3
"""Offline consistency checks for reviewed Gentoo debug attachments."""

import argparse
import hashlib
import io
import json
import re
from pathlib import Path

import pyarrow.parquet as pq

PILOT = "74401795299e7be1654b8dd0f72a8b41ab0f639e"
MANIFEST = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"
SOURCES = "d816a027f196fc4fa25e17e3fa50815deac0e394"
INDEX = "ced4198fb5053b630111b723e75ce6d7ec3384feeafb0659679c056392441e79"
HOST = "https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources"
# Canonical pilot provenance excluding campaign-specific fields (see check_build).
PINS = "9fd0ad6015b7cf31b29579f421b864603da7356383974169edbd9dded47a0ee4"
REQUIRED = {
    "LICENSES.md",
    "recipes.json",
    "base-recipes.json",
    "root-symlinks.json",
    "provenance.json",
    "tools/LICENSE",
    "tools/fetch-case.py",
    "tools/replay.py",
    "build/packages",
    "build/prepare.py",
    "build/filter.py",
    "build/run.sh",
    "build/configure.sh",
    "build/compile.sh",
    "build/capture.sh",
}
HEX = re.compile("[a-f0-9]{64}")
CPV = re.compile(
    r"([\w+][\w.+-]*/[\w+][\w.+-]*)-\d+(?:\.\d+)*[a-z]?"
    r"(?:_(?:alpha|beta|pre|rc|p)\d*)*(?:-r\d+)?",
    re.ASCII,
)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def unique(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, f"duplicate key {key}")
        result[key] = value
    return result


def decode(data):
    return json.loads(data, object_pairs_hook=unique)


def checked(path, digest):
    require(path.is_file() and not path.is_symlink(), f"expected regular file {path}")
    data = path.read_bytes()
    require(hashlib.sha256(data).hexdigest() == digest, f"checksum mismatch {path}")
    return data


def attachments(root, files):
    require(isinstance(files, dict), "expected files map")
    missing = REQUIRED - files.keys()
    require(not missing, f"missing reviewed files {sorted(missing)}")
    result = {}
    for name, digest in sorted(files.items()):
        require(
            name in REQUIRED
            or re.fullmatch(r"(?:build|notices)/[\w+][\w.+-]*", name, re.ASCII),
            f"unexpected path {name}",
        )
        path = root / name
        require(not path.parent.is_symlink(), f"symlink directory {name}")
        text = checked(path, digest).decode()
        require(text.strip() and "\0" not in text, f"empty or invalid text {name}")
        result[name] = text
    for folder in ("build", "tools", "notices"):
        require(not (root / folder).is_symlink(), f"symlink directory {folder}")
        for path in (root / folder).iterdir():
            require(f"{folder}/{path.name}" in files, f"unreviewed attachment {path}")
    return result


def check_build(data, files, targets):
    pins = decode(data["provenance.json"])
    flags = pins.pop("flags")
    require(isinstance(flags, str) and flags.strip(), "missing build flags")
    revision = pins.pop("template_revision", PILOT)
    require(
        revision in (PILOT, "ccdc15369331c3f30017552b19ee2e2250848f6e"),
        "unknown template revision",
    )
    build = {k: v for k, v in files.items() if k.startswith("build/")}
    if (
        "build_sha256" in pins
        or files["provenance.json"]
        != "767ef2d00371c7032a7426f91fdcb400752428d550babb7413a4eeca64f29a44"
    ):
        require(pins.pop("build_sha256", None) == build, "build_sha256 mismatch")
    else:
        # Only the original pilot predates the embedded build map.
        require(
            hashlib.sha256(json.dumps(build, sort_keys=True).encode()).hexdigest()
            == "58f0a5dd393032dd6de1f9cc9ee1f72525fa5d16fd8534f51101466fb19bd5c7",
            "pilot build mismatch",
        )
    canonical = json.dumps(pins, sort_keys=True).encode()
    require(
        hashlib.sha256(canonical).hexdigest() == PINS, "release provenance mismatch"
    )
    require(
        sorted(data["build/packages"].splitlines()) == sorted(targets),
        "build/packages mismatch",
    )
    require(pins["base_tar_sha256"] in data["build/run.sh"], "base.tar reference")
    helpers = pins["bald_scripts"]
    for name, digest in helpers.items():
        require(build.get("build/" + name, digest) == digest, f"helper mismatch {name}")
    for source in [flags, data["LICENSES.md"], *(data[k] for k in build)]:
        for name in re.findall(r"(?:build/|/seed/)([\w.+~/-]+\.(?:sh|py)\b)", source):
            require(
                "build/" + name in build or name in helpers, f"unknown script {name}"
            )
    for script, refs in {
        "run.sh": [
            "build/filter.py",
            "/seed/configure.sh",
            "/seed/capture.sh",
            "build/packages",
        ],
        "configure.sh": ["/seed/ld-capture.py"],
        "capture.sh": ["/seed/compile.sh", "/seed/collect.py", "/seed/packages"],
        "prepare.py": ["bald_scripts", "sources.parquet", "recipes.json"],
    }.items():
        for ref in refs:
            require(ref in data["build/" + script], f"{script} missing reference {ref}")


def check_notices(cpv, expression, data, owners):
    legal = data["LICENSES.md"].replace("&#124;", "|").splitlines()
    require(legal.count(f"| {cpv} | {expression} |") == 1, f"license table {cpv}")
    names = {
        re.sub(r"(?<=\d)\+$", "", term)
        for term in expression.split()
        if term not in ("||", "(", ")") and not term.endswith("?")
    }
    require(names, f"no license tokens {cpv}")
    paths = {f"notices/{name}.txt" for name in names}
    attribution = "notices/" + cpv.replace("/", "__") + ".txt"
    if owners is not None:
        row = owners[cpv]
        listed = row["notices"]
        require(
            row["license"] == expression
            and isinstance(listed, list)
            and len(set(listed)) == len(listed)
            and paths <= set(listed)
            and all(p.startswith("notices/") for p in listed),
            f"owner notices {cpv}",
        )
        paths = set(listed)
        alternatives = {
            "sys-libs/glibc-2.43-r7": [
                "glibc-2.43-COPYING.LESSERv2",
                "glibc-2.43-COPYING.LIB",
                "glibc-2.43-LICENSES",
            ],
            "sys-libs/ncurses-6.5_p20251220": ["ncurses-6.5-COPYING"],
            "sys-libs/zlib-1.4": ["zlib-1.4-LICENSE"],
        }
        require(
            attribution in paths
            or (
                cpv in alternatives
                and all(f"notices/{n}.txt" in paths for n in alternatives[cpv])
            ),
            f"missing attribution {cpv}",
        )
    else:
        paths.add(attribution)
    require(
        paths <= data.keys(), f"missing notices {cpv} {sorted(paths - data.keys())}"
    )


def archive_key(cpv, archive, index, distfiles):
    name, size, digest, url = (archive[k] for k in ("file", "size", "sha256", "url"))
    require(
        re.fullmatch(r"[\w+][\w.+~-]*", name, re.ASCII)
        and HEX.fullmatch(digest)
        and type(size) is int
        and size > 0,
        f"invalid archive {cpv} {name}",
    )
    bucket = hashlib.blake2b(name.encode()).hexdigest()[:2]
    key = f"distfiles/{bucket}/{name}"
    if url == f"{HOST}/resolve/{SOURCES}/{key}":
        require(
            (cpv, key, digest, size) in index, f"release source mismatch {cpv} {name}"
        )
    else:
        require(
            url == f"https://distfiles.gentoo.org/{key}" and distfiles is not None,
            f"invalid URL or missing --distfiles for {name}",
        )
        path = distfiles / name
        require(
            path.is_file() and not path.is_symlink() and path.stat().st_size == size,
            f"invalid distfile {name}",
        )
        with path.open("rb") as stream:
            require(
                hashlib.file_digest(stream, "sha256").hexdigest() == digest,
                f"distfile checksum {name}",
            )
    return name, digest, size


def review(root, reviewed, source_index, distfiles=None, public_rows=None):
    files = reviewed.get("files", reviewed)
    owners = reviewed.get("owners")
    require("owners" not in reviewed or isinstance(owners, dict), "invalid owners")
    require(not root.is_symlink(), "symlink metadata root")
    data = attachments(root, files)
    if public_rows is None:
        for path in root.iterdir():
            require(
                path.name in files or path.name in ("build", "tools", "notices"),
                f"unexpected staged path {path.name}",
            )
    require(
        files["root-symlinks.json"]
        == "c2a51d10fc2220a26b48f7619037944f7f27fdee1dc0486f6a7782dfce29b992",
        "root symlinks mismatch",
    )
    require(f"{HOST}/tree/{SOURCES}" in data["LICENSES.md"], "legal source pin")
    for path in re.findall(r"notices/[\w.+~/-]+[.]txt", data["LICENSES.md"]):
        require(path in data, f"missing notice reference {path}")
    columns = ["cpv", "file", "sha256", "size"]
    table = pq.read_table(io.BytesIO(checked(source_index, INDEX)), columns=columns)
    index = set(zip(*(table[c].to_pylist() for c in columns)))
    tree_hashes = {}
    targets, packages, hashes, rows = set(), set(), {}, {}
    for target, filename in [(True, "recipes.json"), (False, "base-recipes.json")]:
        recipes = decode(data[filename])
        require(isinstance(recipes, list), filename)
        for recipe in recipes:
            cpv = recipe["cpv"]
            match = CPV.fullmatch(cpv)
            require(match and cpv not in packages, f"invalid or duplicate CPV {cpv}")
            packages.add(cpv)
            flags = recipe["effective" if target else "flags"]
            expression = flags["LICENSE"].strip()
            check_notices(cpv, expression, data, owners)
            if target:
                targets.add(cpv)
                tree = recipe["files"]
                cp = match[1]
                require(
                    f"{cp}/{cpv.split('/')[1]}.ebuild" in tree
                    and f"{cp}/Manifest" in tree,
                    f"missing tree references {cpv}",
                )
                for path, digest in tree.items():
                    require(
                        path.startswith((cp + "/", "eclass/"))
                        and not {"", ".", ".."}.intersection(path.split("/"))
                        and "\\" not in path
                        and HEX.fullmatch(digest)
                        and tree_hashes.setdefault(path, digest) == digest,
                        f"tree file {path}",
                    )
            else:
                require(
                    recipe["location"] == "var/db/pkg/" + cpv
                    and HEX.fullmatch(recipe["ebuild_sha256"])
                    and HEX.fullmatch(recipe["build_environment_sha256"]),
                    f"base recipe {cpv}",
                )
            archives = recipe["archives"]
            require(isinstance(archives, list) and archives, f"missing archives {cpv}")
            for archive in archives:
                name, digest, size = archive_key(cpv, archive, index, distfiles)
                require(
                    (cpv, name) not in rows
                    and hashes.setdefault(name, (digest, size)) == (digest, size),
                    f"duplicate or conflicting archive {name}",
                )
                rows[cpv, name] = dict(archive, cpv=cpv, license=expression)
            if target:
                require(
                    sorted(flags["A"].split()) == sorted(a["file"] for a in archives),
                    f"effective archives {cpv}",
                )
    require(targets, "no targets")
    if owners is not None:
        require(owners.keys() == packages, "owner coverage")
    if public_rows is not None:
        require(
            unique(((r["cpv"], r["file"]), r) for r in public_rows) == rows,
            "published source rows mismatch",
        )
    check_build(data, files, targets)
    return {
        "targets": len(targets),
        "installed": len(packages - targets),
        "archives": len(rows),
        "notices": sum(k.startswith("notices/") for k in files),
        "attachments": len(files),
    }


def pilot(root):
    manifest = checked(root / "SHA256SUMS", MANIFEST)
    sums = {
        name: h
        for h, name in (line.split("  ") for line in manifest.decode().splitlines())
    }
    rows = pq.read_table(
        io.BytesIO(checked(root / "sources.parquet", sums["sources.parquet"]))
    )
    return {
        k: v for k, v in sums.items() if k in REQUIRED or k.startswith("notices/")
    }, rows.to_pylist()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--metadata", type=Path, required=True)
    parser.add_argument("--source-index", type=Path, required=True)
    parser.add_argument("--distfiles", type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument(
        "--review",
        type=Path,
        help="JSON files map or object containing files and optional owners",
    )
    mode.add_argument(
        "--pilot", action="store_true", help="use pinned public pilot manifest"
    )
    args = parser.parse_args()
    try:
        if args.pilot:
            reviewed, rows = pilot(args.metadata)
        else:
            reviewed, rows = decode(args.review.read_bytes()), None
        print(
            json.dumps(
                review(
                    args.metadata, reviewed, args.source_index, args.distfiles, rows
                ),
                sort_keys=True,
            )
        )
    except (OSError, ValueError, TypeError, KeyError, AttributeError) as error:
        parser.exit(1, f"attachment review failed: {error}\n")


if __name__ == "__main__":
    main()
