#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow>=17"]
# ///
"""Stage reviewed Gentoo debug attachments offline. See review-metadata.md."""

import argparse
import hashlib
import json
import re
import sys
import tarfile
import tempfile
from pathlib import Path

import pyarrow.parquet as pq

REVISION = "ccdc15369331c3f30017552b19ee2e2250848f6e"
TEMPLATE_SUMS = "007cee97735b379933ba6a0880298b8872a81e5b8722f694b1a46fe5d8af035f"
BUILD = [
    "capture.sh",
    "compile.sh",
    "configure.sh",
    "filter.py",
    "prepare.py",
    "run.sh",
]
TOOLS = ["LICENSE", "fetch-case.py", "replay.py"]
FLAGS = [
    "CFLAGS",
    "CXXFLAGS",
    "LDFLAGS",
    "USE",
    "LICENSE",
    "RESTRICT",
    "INHERITED",
    "CHOST",
    "A",
]
RELEASE = ["keyword", "package_use", "accept_keywords", "release_ldflags"]
HEX = re.compile("[a-f0-9]{64}")


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def checked(path, expected):
    with path.open("rb") as stream:
        require(
            hashlib.file_digest(stream, "sha256").hexdigest() == expected,
            f"checksum mismatch: {path}",
        )
    return path


def encode(value):
    return (json.dumps(value, sort_keys=True, indent=1) + "\n").encode()


def require_files(paths):
    missing = [str(path) for path in paths if not path.is_file()]
    require(not missing, "missing files: " + ", ".join(missing))


def template(args):
    root = args.template
    sums = checked(root / "SHA256SUMS", TEMPLATE_SUMS)
    hashes = {
        name: h
        for h, name in (line.split("  ", 1) for line in sums.read_text().splitlines())
    }
    names = [
        "provenance.json",
        "root-symlinks.json",
        "recipes.json",
        "base-recipes.json",
    ]
    names.extend("tools/" + name for name in TOOLS)
    if not args.build:
        names.extend("build/" + name for name in BUILD)
    paths = [root / name for name in names]
    if args.build:
        paths.extend(args.build / name for name in BUILD)
    require_files(paths)
    files = {}
    for name in names:
        files[name] = checked(root / name, hashes[name]).read_bytes()
    if args.build:
        for name in BUILD:
            data = (args.build / name).read_bytes()
            require(data.strip(), f"empty build/{name}")
            files["build/" + name] = data
    return files


def pool(data, extras, wanted):
    rows = {}

    def add(records):
        for row in records:
            cpv = row["cpv"]
            if cpv in wanted:
                row.pop("effective", None)
                require(rows.setdefault(cpv, row) == row, f"conflicting recipes: {cpv}")

    add(json.loads(data))
    for sha, path in extras:
        add(json.loads(checked(Path(path), sha).read_bytes()))
    return rows


def selection(path):
    review = json.loads(path.read_bytes())
    packages, owners = review["packages"], review["owners"]
    require(
        packages and isinstance(packages, dict) and isinstance(owners, (list, dict)),
        "expected packages mapping and owners list or mapping",
    )
    require(len(set(owners)) == len(owners), "duplicate owners")
    for cpv in owners:
        require(
            re.fullmatch(r"[\w+-]+/[\w+.-]+-[0-9][\w.~-]*", cpv), f"invalid owner {cpv}"
        )
    for cpv, row in packages.items():
        cp = row["cp"]
        require(
            cpv in owners
            and re.fullmatch(r"[\w+-]+/[\w+.-]+", cp)
            and re.fullmatch(re.escape(cp) + r"-[0-9][\w.~-]*", cpv),
            f"invalid or unreviewed target {cpv}",
        )
        for case in row.get("approved", {}).values():
            for owner in case["input_owners"].values():
                require(
                    owner in owners and (owner == cpv or owner not in packages),
                    f"{cpv}: unreviewed or cross-target owner {owner}",
                )
    return packages, owners


def check_flags(cpv, flags, owners):
    license = flags["LICENSE"].strip()
    require(license, "missing LICENSE")
    if isinstance(owners, dict):
        owner = owners[cpv]
        require(
            owner.get("license", license) == license
            and owner.get("redistributable", True) is True,
            "owner review mismatch",
        )
    require(
        not set(re.split(r"[()\s]+", flags.get("RESTRICT", "")))
        & {"bindist", "mirror", "fetch"},
        "restricted package",
    )


def capture(root, cpv, owners):
    path = root / cpv.replace("/", "__")
    require_files(path / name for name in ("status", "build.ns", "effective.json"))
    require(int((path / "status").read_text()) == 0, "failed build")
    require(int((path / "build.ns").read_text()) >= 0, "invalid build.ns")
    raw = json.loads((path / "effective.json").read_bytes())
    flags = {key: raw[key] for key in FLAGS if key in raw}
    require(
        set(FLAGS[:6]) <= flags.keys()
        and all(isinstance(v, str) for v in flags.values()),
        "missing or invalid effective fields: "
        + str(sorted(set(FLAGS[:6]) - flags.keys())),
    )
    check_flags(cpv, flags, owners)
    for key in ("CFLAGS", "CXXFLAGS"):
        tokens = flags[key].split()
        require(
            [t for t in tokens if t.startswith("-O")][-1:] == ["-O0"]
            and [t for t in tokens if re.fullmatch("-g[0-3]?", t)][-1:]
            in (["-g"], ["-g2"], ["-g3"]),
            f"invalid debug {key}",
        )
    return flags


def tree_files(path, pins, packages, captures, upstream):
    # A directory needs independent recipe digests. A pinned tar can also
    # supply package directories for CPVs without published debug recipes.
    if path.is_dir():
        result = {}
        for cpv in captures:
            require(
                "files" in upstream[cpv],
                f"{cpv}: missing pinned recipe for extracted tree",
            )
            for name, sha in upstream[cpv]["files"].items():
                require(
                    not Path(name).is_absolute() and ".." not in Path(name).parts, name
                )
                file = checked(path / name, sha)
                result[name] = (
                    sha,
                    file.read_bytes() if file.name == "Manifest" else None,
                )
        return result
    checked(path, pins["tree_archive_sha256"])
    prefixes = {packages[c]["cp"] for c in captures}
    result = {}
    with tarfile.open(path, "r|gz") as archive:
        for member in archive:
            name = member.name.partition("/")[2]
            if member.isfile() and (
                name.startswith("eclass/")
                or "/".join(name.split("/", 2)[:2]) in prefixes
            ):
                data = archive.extractfile(member).read()
                result[name] = (
                    digest(data),
                    data if name.endswith("/Manifest") else None,
                )
        require(archive.pax_headers.get("comment") == pins["tree"], "wrong Gentoo tree")
    return result


def archives(cpv, entries, index, url, distfiles, errors):
    require(entries, "missing archives")
    seen = set()
    for entry in entries:
        name, sha, size, source = (entry[k] for k in ("file", "sha256", "size", "url"))
        require(
            re.fullmatch(r"[\w+][\w.+~-]*", name)
            and name not in seen
            and HEX.fullmatch(sha)
            and size > 0,
            f"invalid archive {name}",
        )
        seen.add(name)
        if source.startswith(url):
            key = source.removeprefix(url)
            require(
                Path(key).name == name and index.get((cpv, name)) == (key, sha, size),
                f"unverified source {name}",
            )
        else:
            require(
                re.fullmatch(
                    r"https://distfiles\.gentoo\.org/distfiles/(?:[0-9a-f]{2}/)?"
                    + re.escape(name),
                    source,
                ),
                f"invalid mirror for {name}",
            )
            try:
                require(
                    checked(distfiles / name, sha).stat().st_size == size,
                    f"wrong size {name}",
                )
            except (ValueError, OSError) as exc:
                errors.append(f"{cpv}: {exc}")


def from_manifest(cpv, flags, manifest, index, url, distfiles):
    require(
        flags.get("A"), "missing capture A (archive list) and no pinned debug recipe"
    )
    entries = {}
    for line in manifest.decode().splitlines():
        parts = line.split()
        if parts[:1] == ["DIST"]:
            entries[parts[1]] = (
                int(parts[2]),
                dict(zip(parts[3::2], parts[4::2], strict=True)),
            )
    result = []
    missing = [
        str(distfiles / name)
        for name in flags["A"].split()
        if re.fullmatch(r"[\w+][\w.+~-]*", name)
        and (cpv, name) not in index
        and not (distfiles / name).is_file()
    ]
    require(not missing, "missing distfiles: " + ", ".join(missing))
    for name in flags["A"].split():
        require(
            name in entries and re.fullmatch(r"[\w+][\w.+~-]*", name),
            f"missing Manifest DIST {name}",
        )
        size, hashes = entries[name]
        if (cpv, name) in index:
            key, sha, length = index[cpv, name]
            require(size == length, f"Manifest size mismatch {name}")
            source = url + key
        else:
            file = distfiles / name
            with file.open("rb") as stream:
                require(
                    hashlib.file_digest(stream, "blake2b").hexdigest()
                    == hashes["BLAKE2B"].lower(),
                    f"Manifest mismatch {name}",
                )
                stream.seek(0)
                sha = hashlib.file_digest(stream, "sha256").hexdigest()
            bucket = hashlib.blake2b(name.encode()).hexdigest()[:2]
            source = f"https://distfiles.gentoo.org/distfiles/{bucket}/{name}"
        result.append({"file": name, "sha256": sha, "size": size, "url": source})
    return result


def target(cpv, cp, flags, original, files, index, url, args):
    paths = {
        name: value[0] for name, value in files.items() if name.startswith(cp + "/")
    }
    ebuild = cp + "/" + cpv.split("/")[1] + ".ebuild"
    for key in [ebuild, cp + "/Manifest"]:
        require(key in paths, f"missing {key}")
    for ec in flags.get("INHERITED", "").split():
        key = f"eclass/{ec}.eclass"
        require(key in files, f"missing {key}")
        paths[key] = files[key][0]
    if "files" in original:
        require(ebuild in original["files"], f"missing upstream {ebuild}")
        for key, sha in original["files"].items():
            require(key in files and files[key][0] == sha, f"missing or changed {key}")
            paths[key] = sha
    entries = original.get("archives")
    if entries is None:
        entries = from_manifest(
            cpv, flags, files[cp + "/Manifest"][1], index, url, args.distfiles
        )
    if "A" in flags:
        require(
            set(flags["A"].split()) == {e["file"] for e in entries},
            "capture A differs from archives",
        )
    return dict(
        cpv=cpv,
        effective=flags,
        files=paths,
        archives=entries,
        **{k: original[k] for k in RELEASE},
    )


def stage(args):
    packages, owners = selection(args.review)
    files = template(args)
    pins = json.loads(files.pop("provenance.json"))
    upstream = pool(files.pop("recipes.json"), args.recipes, packages)
    base = pool(
        files.pop("base-recipes.json"), args.base_recipes, set(owners) - packages.keys()
    )
    release = pins["release_files"]
    url = f"https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/resolve/{pins['sources']}/"
    index = {}
    for row in pq.read_table(
        checked(args.source_index, release["src/sources.parquet"])
    ).to_pylist():
        if row["cpv"] in owners:
            index[row["cpv"], Path(row["file"]).name] = (
                row["file"],
                row["sha256"],
                row["size"],
            )
    if args.release_packages:
        keys = [
            "cpv",
            "tree_commit",
            "keyword",
            "package_use",
            "accept_keywords",
            "ldflags",
        ]
        for row in pq.read_table(
            checked(args.release_packages, release["packages.parquet"]), columns=keys
        ).to_pylist():
            if row["cpv"] in packages and row["cpv"] not in upstream:
                require(row["tree_commit"] == pins["tree"], "wrong release tree")
                upstream[row["cpv"]] = dict(row, release_ldflags=row["ldflags"])
    errors, captures, targets = [], {}, []
    for cpv in sorted(owners):
        try:
            if cpv in packages:
                require(cpv in upstream, "missing upstream recipe or release package")
                captures[cpv] = capture(args.captures, cpv, owners)
            else:
                require(cpv in base, "missing base recipe")
                row = base[cpv]
                require(
                    row["location"] == "var/db/pkg/" + cpv
                    and HEX.fullmatch(row["ebuild_sha256"])
                    and HEX.fullmatch(row["build_environment_sha256"]),
                    "invalid base recipe",
                )
                check_flags(cpv, row["flags"], owners)
                archives(cpv, row["archives"], index, url, args.distfiles, errors)
        except (OSError, ValueError, KeyError, TypeError) as exc:
            errors.append(f"{cpv}: {exc}")
    if captures:
        try:
            tree = tree_files(args.tree, pins, packages, captures, upstream)
        except (OSError, ValueError, KeyError) as exc:
            raise ValueError("\n".join([*errors, str(exc)])) from exc
        for cpv, flags in captures.items():
            try:
                row = target(
                    cpv,
                    packages[cpv]["cp"],
                    flags,
                    upstream[cpv],
                    tree,
                    index,
                    url,
                    args,
                )
                archives(cpv, row["archives"], index, url, args.distfiles, errors)
                targets.append(row)
            except (OSError, ValueError, KeyError, TypeError) as exc:
                errors.append(f"{cpv}: {exc}")
    require(not errors, "\n".join(errors))
    files["recipes.json"] = encode(targets)
    files["base-recipes.json"] = encode([base[c] for c in sorted(base)])
    files["build/packages"] = "".join(c + "\n" for c in captures).encode()
    pins["flags"] = (
        "See effective CFLAGS and CXXFLAGS in recipes.json and build/compile.sh"
    )
    pins["template_revision"] = REVISION
    pins["build_sha256"] = {
        k: digest(v) for k, v in files.items() if k.startswith("build/")
    }
    files["provenance.json"] = encode(pins)
    return files


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    for key in (
        "template",
        "review",
        "captures",
        "tree",
        "source-index",
        "distfiles",
        "out",
    ):
        parser.add_argument("--" + key, type=Path, required=True)
    parser.add_argument("--release-packages", type=Path)
    parser.add_argument("--build", type=Path, help="actual campaign build directory")
    for key in ("recipes", "base-recipes"):
        parser.add_argument(
            "--" + key, nargs=2, action="append", default=[], metavar=("SHA256", "PATH")
        )
    args = parser.parse_args(argv)
    try:
        require(
            not args.out.exists() and not args.out.is_symlink(),
            f"destination exists: {args.out}",
        )
        files = stage(args)
        args.out.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=args.out.parent) as tmp:
            for name, data in files.items():
                path = Path(tmp) / name
                path.parent.mkdir(exist_ok=True)
                path.write_bytes(data)
            Path(tmp).rename(args.out)
        print(
            json.dumps(
                {k: digest(v) for k, v in files.items()}, sort_keys=True, indent=2
            )
        )
    except (
        OSError,
        ValueError,
        KeyError,
        TypeError,
        AttributeError,
        tarfile.TarError,
    ) as exc:
        print(f"review_metadata: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
