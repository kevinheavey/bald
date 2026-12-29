"""Offline private installed evidence for one pinned util-linux build."""

import argparse
import hashlib
import json
import re
import sys
import tarfile
from pathlib import Path

import pyarrow.parquet as pq

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import base_evidence as base
from base_evidence import require, sha, verify

REVISION = "74401795299e7be1654b8dd0f72a8b41ab0f639e"
PART = "gentoo-debug/recovery-20261230/w001/part-01"
MANIFEST = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"
PF = "util-linux-2.42.3"
CPV = "sys-apps/" + PF
VDB = "var/db/pkg/" + CPV
PACKAGE = "gentoo/sys-apps/util-linux/"
ARCHIVE = PF + ".tar.xz"
LIBS = ("libuuid", "libmount", "libblkid", "libsmartcols", "libfdisk")
PARSERS = {"libsmartcols/src/filter-parser." + ext for ext in ("c", "h")}


def checksums(path, digest):
    verify(path, digest)
    return {
        name: digest
        for digest, name in (
            line.split("  ", 1) for line in path.read_text().splitlines()
        )
    }


def source_files(root, pins):
    sums = checksums(root / "SHA256SUMS", pins["src/SHA256SUMS"])
    index = root / "sources.parquet"
    entry = base.release_index(index, pins["src/sources.parquet"], [CPV])[CPV]
    require(set(entry) == {ARCHIVE}, "unexpected release archives")
    (license_row,) = pq.read_table(index, filters=[("cpv", "=", CPV)]).to_pylist()
    license = license_row["license"]
    paths = {
        PACKAGE + "Manifest",
        PACKAGE + PF + ".ebuild",
        license_row["file"],
        *(p for p in sums if p.startswith(PACKAGE + "files/")),
        *("gentoo/licenses/" + token.rstrip("+") for token in license.split()),
    }
    for path in sorted(paths):
        verify(root / path, sums[path])
    ebuild = (root / PACKAGE / (PF + ".ebuild")).read_text().splitlines()
    require(f'LICENSE="{license}"' in ebuild, "source LICENSE mismatch")
    require('RESTRICT="!test? ( test )"' in ebuild, "unexpected source restrictions")
    archive = root / license_row["file"]
    verify(archive, entry[ARCHIVE]["sha256"])
    data = archive.read_bytes()
    require(len(data) == entry[ARCHIVE]["size"], "wrong archive size")
    dist = f"DIST {ARCHIVE} {len(data)} BLAKE2B {hashlib.blake2b(data).hexdigest()} SHA512 {hashlib.sha512(data).hexdigest()}"
    require(
        dist in (root / PACKAGE / "Manifest").read_text().splitlines(), "DIST mismatch"
    )
    return entry, license, archive, {p: sums[p] for p in sorted(paths)}


def notices(archive):
    """Retain original file bytes or complete leading comment blocks."""
    wanted = {
        "COPYING",
        "AUTHORS",
        "README.licensing",
        *(lib + "/COPYING" for lib in LIBS),
    }
    result = {}
    with tarfile.open(archive) as tar:
        for member in tar:
            name = member.name.removeprefix(PF + "/")
            if not member.isfile():
                continue
            if name in wanted or name.startswith("Documentation/licenses/COPYING."):
                result[name] = tar.extractfile(member).read()
            elif name.partition("/")[0] in (*LIBS, "lib", "include") and name.endswith(
                (".c", ".h", ".h.in")
            ):
                data = tar.extractfile(member).read()
                match = re.match(rb"(?:\s*(?:/\*.*?\*/|//[^\n]*))+", data, re.S)
                if match and re.search(
                    rb"copyright|SPDX-License-Identifier|permission is hereby",
                    match[0],
                    re.I,
                ):
                    result[name + ".header"] = match[0]
    require(wanted <= result.keys(), "missing upstream notices")
    for name in PARSERS:
        require(
            b"version 2.2 of Bison." in result[name + ".header"],
            "missing Bison exception",
        )
    return result


def inventory(contents, files, links):
    """Check both directions and resolve only recorded sibling links."""
    records = {}
    for line in contents.decode().splitlines():
        fields = line.split()
        if fields[0] not in ("obj", "sym") or not re.fullmatch(
            r"/usr/lib(?:32|64)?/[^/]+\.so(?:\.\d+)*", fields[1]
        ):
            continue
        path = fields[1]
        require(path not in records, f"duplicate CONTENTS entry {path}")
        records[path] = fields
    require(
        files and records.keys() == files.keys() | links.keys(),
        "library inventory mismatch",
    )
    result = {}
    for path, fields in sorted(records.items()):
        target = path
        seen = set()
        while target in links:
            require(target not in seen, f"link cycle {path}")
            seen.add(target)
            name = links[target]
            require(
                "/" not in name and records[target][0:4] == ["sym", target, "->", name],
                f"link mismatch {target}",
            )
            target = str(Path(target).with_name(name))
        require(target in files, f"unowned link target {target}")
        data = files[target]
        md5 = hashlib.md5(data, usedforsecurity=False).hexdigest()
        require(
            records[target][:3] == ["obj", target, md5] and data.startswith(b"\x7fELF"),
            f"object mismatch {target}",
        )
        result[path] = {"real_path": target, "sha256": sha(data), "size": len(data)}
        if path in links:
            result[path]["link"] = links[path]
    return result


def installed(path, sources, archives, license):
    vdb = base.installed(path, [CPV], None)
    contents = None
    files, links = {}, {}
    with tarfile.open(path) as tar:
        for member in tar:
            name = "/" + member.name.removeprefix("./")
            if name == "/" + VDB + "/CONTENTS":
                contents = tar.extractfile(member).read()
            elif re.fullmatch(
                r"/usr/lib(?:32|64)?/(" + "|".join(LIBS) + r")\.so(?:\.\d+)*", name
            ):
                if member.issym():
                    links[name] = member.linkname
                else:
                    require(member.isfile(), f"unexpected member {name}")
                    files[name] = tar.extractfile(member).read()
    require(contents, "missing util-linux CONTENTS")
    flags = {
        Path(k).name: v.decode().strip()
        for k, v in vdb.items()
        if not k.endswith((".ebuild", ".bz2", "/RESTRICT")) and v.strip()
    }
    require(flags["LICENSE"] == license, "installed LICENSE mismatch")
    expected = {
        "cpv": CPV,
        "location": VDB,
        "flags": flags,
        "archives": list(archives.values()),
        "ebuild_sha256": sources[PACKAGE + PF + ".ebuild"],
        "build_environment_sha256": sha(vdb[VDB + "/environment.bz2"]),
    }
    row, restrict = base.recipe(CPV, vdb, expected, archives)
    require(
        restrict == "test" and "test" not in flags["USE"].split(),
        "unexpected installed test restriction",
    )
    return row, restrict, inventory(contents, files, links), sha(contents)


def stage(root, out):
    sums = checksums(root / "SHA256SUMS", MANIFEST)
    for name in ("provenance.json", "invocations.parquet"):
        verify(root / name, sums[name])
    pins = json.loads((root / "provenance.json").read_bytes())
    require(pins["sources"] == base.SOURCES, "wrong source revision")
    release = pins["release_files"]
    verify(root / "release.parquet", release["objects.parquet"])
    verify(root / "base.tar", pins["base_tar_sha256"])
    src = root / "src"
    archives, license, archive, sources = source_files(src, release)
    row, restrict, paths, contents_hash = installed(
        root / "base.tar", sources, archives, license
    )
    objects = pq.read_table(
        root / "release.parquet",
        filters=[("sha256", "in", list({p["sha256"] for p in paths.values()}))],
    ).to_pylist()
    shared = {o["sha256"]: o for o in objects if o["shared"]}
    for digest, obj in shared.items():
        blob = root / "shared" / digest
        require(blob.stat().st_size == obj["size"], f"wrong object size {digest}")
        verify(blob, digest)
    cases = pq.read_table(root / "invocations.parquet", columns=["case_id", "inputs"])
    uses = [
        case["case_id"]
        for case in cases.to_pylist()
        if any(i["owner"] == CPV for i in case["inputs"])
    ]
    attribution = notices(archive)
    out.mkdir()

    def save(name, data):
        path = out / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        return {"path": name, "sha256": sha(data)}

    def write(name, obj):
        return save(name, (json.dumps(obj, sort_keys=True, indent=1) + "\n").encode())[
            "sha256"
        ]

    recipe_hash = write("base-recipes.json", [row])
    owner = {
        "license": license,
        "restrict": restrict,
        "texts": {
            Path(p).name: save(p, (src / p).read_bytes())
            for p in sources
            if p.startswith("gentoo/licenses/")
        },
        "upstream": [
            save(PF + "/" + name, data) for name, data in sorted(attribution.items())
        ],
        "exceptions": [
            "GNU Bison parser skeleton special exception in libsmartcols/src/filter-parser.c and .h. Verify applicability separately."
        ],
    }
    matches = {obj["sha256"] for obj in objects}
    write(
        "base-evidence.json",
        {
            "source_restrict": "!test? ( test )",
            "missing_release_paths": [
                p for p, item in paths.items() if item["sha256"] not in matches
            ],
            "owners": {CPV: owner},
            "review_required": True,
            "revision": REVISION,
            "part": PART,
            "manifest_sha256": MANIFEST,
            "base_tar_sha256": pins["base_tar_sha256"],
            "base_recipes_sha256": recipe_hash,
            "sources": base.SOURCES,
            "source_files": sources,
            "source_index_sha256": release["src/sources.parquet"],
            "source_manifest_sha256": release["src/SHA256SUMS"],
            "contents_sha256": contents_hash,
            "installed_paths": paths,
            "shared_paths": {
                p: CPV for p, item in paths.items() if item["sha256"] in shared
            },
            "release_objects": objects,
            "release_objects_sha256": release["objects.parquet"],
            "pilot_cases": uses,
            "gaps": [
                "No independent debug capture ownership assignments.",
                "No rebuild or verification of patch application, generated configuration or exact translation units.",
                "Leading source comments only. Attribution completeness and exception applicability require review.",
            ],
        },
    )
    return recipe_hash


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    try:
        print(stage(args.root, args.out))
    except (OSError, ValueError, KeyError, tarfile.TarError) as error:
        sys.exit(f"Missing or invalid UtilBase evidence: {error}")
