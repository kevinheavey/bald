#!/usr/bin/env python3
"""Extract private installed evidence for two CPVs. No review decisions."""

import argparse
import hashlib
import json
import posixpath
import sys
import tarfile
from pathlib import Path

import pyarrow as pa
import pyarrow.parquet as pq

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import base_evidence as base
from base_evidence import require

REV = "74401795299e7be1654b8dd0f72a8b41ab0f639e"
PILOT = "gentoo-debug/recovery-20261230/w001/part-01"
POOL = "gentoo-debug/recovery-20261229-b/w001/part-01"
MANIFEST = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"
ZLIB = "sys-libs/zlib-1.4"
OWNERS = (base.NC, ZLIB)


def pilot(root, pool):
    base.verify(root / "SHA256SUMS", MANIFEST)
    for line in (root / "SHA256SUMS").read_text().splitlines():
        digest, name = line.split("  ", 1)
        if name in ("provenance.json", "objects.parquet", "base-recipes.json"):
            base.verify(root / name, digest)
    pins = json.loads((root / "provenance.json").read_bytes())
    require(pins["sources"] == pool["sources"] == base.SOURCES, "source revision")
    require(pins["base_tar_sha256"] == pool["base_tar_sha256"], "different base")
    key = "src/sources.parquet"
    require(pins["release_files"][key] == pool["release_files"][key], "source index")
    rows = json.loads((root / "base-recipes.json").read_bytes())
    objects = pq.read_table(root / "objects.parquet", columns=["owners"])
    require(not any(r["cpv"] in OWNERS for r in rows), "unexpected pilot recipe")
    require(
        not any(set(o) & set(OWNERS) for o in objects["owners"].to_pylist()),
        "unexpected pilot owner",
    )


def inputs(read):
    def table(name):
        return pq.read_table(pa.BufferReader(read(name))).to_pylist()

    objects = {
        r["sha256"]: r
        for r in table("objects.parquet")
        if set(r["owners"]).intersection(OWNERS)
    }
    result = []
    for row in table("invocations.parquet"):
        for i in row["inputs"]:
            if i["owner"] not in OWNERS:
                continue
            obj = objects[i["sha256"]]
            require(
                obj["owners"] == [i["owner"]] and obj["size"] == i["size"],
                "object owner or size",
            )
            result.append(
                {
                    "case_id": row["case_id"],
                    "owner": i["owner"],
                    "path": i["path"],
                    "real_path": i["real_path"],
                    "symlinks": json.loads(i["symlinks"]),
                    "size": i["size"],
                    "sha256": i["sha256"],
                }
            )
    require(
        {i["owner"] for i in result} == set(OWNERS)
        and {i["sha256"] for i in result} == objects.keys(),
        "incomplete inputs",
    )
    return result


def check_file(item, files, links, contents):
    path = posixpath.normpath(item["path"])
    for link in item["symlinks"]:
        target = link["target"]
        require(
            path == link["link"]
            and links.get(path) == target
            and f"sym {path} -> {target}" in contents,
            f"wrong symlink {path}",
        )
        path = posixpath.normpath(posixpath.join(posixpath.dirname(path), target))
    require(path == item["real_path"], "wrong installed path")
    data = files[path]
    require(
        len(data) == item["size"] and base.sha(data) == item["sha256"],
        f"wrong library {path}",
    )
    md5 = hashlib.md5(data, usedforsecurity=False).hexdigest()
    require(f"obj {path} {md5}" in contents, f"missing CONTENTS entry {path}")


def installed(archive, cases):
    records = {o: f"/var/db/pkg/{o}/CONTENTS" for o in OWNERS}
    wanted = set(records.values()) | {i["real_path"] for i in cases}
    aliases = {s["link"] for i in cases for s in i["symlinks"]}
    files, links = {}, {}
    with tarfile.open(archive) as tar:
        for entry in tar:
            path = "/" + entry.name.removeprefix("./")
            if path in aliases:
                require(entry.issym() and path not in links, f"invalid link {path}")
                links[path] = entry.linkname
            elif path in wanted:
                require(entry.isfile() and path not in files, f"invalid file {path}")
                files[path] = tar.extractfile(entry).read()
    for item in cases:
        data = files[records[item["owner"]]]
        check_file(
            item,
            files,
            links,
            {s.rsplit(" ", 1)[0] for s in data.decode().splitlines()},
        )
        item["contents_sha256"] = base.sha(data)


def extract(root, archive, out):
    pool = root / "pool"
    pins, _, read = base.public(pool)
    pilot(root, pins)
    cases = inputs(read)
    index = root / "sources.parquet"
    base.verify(index, pins["release_files"]["src/sources.parquet"])
    require(
        set(pq.read_table(index, columns=["cpv"])["cpv"].to_pylist()).isdisjoint(
            OWNERS
        ),
        "unexpected source rows",
    )
    require(not out.exists(), "output already exists")
    base.verify(archive, pins["base_tar_sha256"])
    installed(archive, cases)
    base.stage(
        argparse.Namespace(
            owner=OWNERS,
            public_part=pool,
            base_tar=archive,
            source_index=index,
            distfiles=root / "dist",
            out=out,
        )
    )
    evidence = json.loads((out / "base-evidence.json").read_bytes())
    evidence.update(
        revision=REV,
        part=POOL,
        pilot=PILOT,
        pilot_manifest_sha256=MANIFEST,
        pilot_inputs=[],
        pool_inputs=cases,
        gaps=[
            "Neither owner appears in pilot objects or base recipes.",
            "Neither CPV appears in release sources.parquet. Sources verified at Gentoo.",
            "No per-file exception or attribution completeness assessment.",
            "No full patch replay or rebuild.",
            "zlib has no installed RESTRICT file. Its saved environment declares an empty value.",
        ],
    )
    recipes = json.loads((out / "base-recipes.json").read_bytes())
    for recipe in recipes:
        owner = recipe["cpv"]
        info = evidence["owners"][owner]
        upstream = info["upstream"][0]
        text = (out / upstream["path"]).read_text()
        info["attribution"] = [
            line.strip()
            for line in text.splitlines()
            if line.startswith(("Copyright 1", "Copyright 2", " (C)"))
        ]
        require(info["attribution"], "missing attribution")
        archives = {a["file"]: a for a in recipe["archives"]}
        upstream["archive_sha256"] = archives[upstream["archive"]]["sha256"]
        if "patch" in upstream:
            upstream["patch_sha256"] = archives[upstream["patch"]]["sha256"]
        info["gentoo_distfiles_verified"] = len(recipe["archives"])
        info["ebuild_sha256"] = recipe["ebuild_sha256"]
        info["build_environment_sha256"] = recipe["build_environment_sha256"]
        info["saved_restrict_tokens"] = sorted(set(info["restrict"].split()))
        if owner == base.NC:
            info["exceptions"].append(
                "Check notice retention and the copyright holders' name-use clause."
            )
        else:
            info["exceptions"].append(
                "Check origin, marking of altered sources and source notice retention."
            )
    (out / "base-evidence.json").write_text(
        json.dumps(evidence, indent=2, sort_keys=True) + "\n"
    )
    return evidence


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("root", "base_tar", "out"):
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    try:
        extract(args.root, args.base_tar, args.out)
    except (ValueError, KeyError, OSError, EOFError, tarfile.TarError) as exc:
        sys.exit(f"TerminalBase evidence missing or inconsistent: {exc}")
