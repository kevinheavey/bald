"""Recover the audited Desktop gap without evaluating ebuilds."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import shutil
import sys
import tarfile

import pyarrow as pa
import pyarrow.parquet as pq

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import sources
from source_gaps.Libraries import resolve as lib
from source_gaps.OCaml.resolve import PINS, check_set, rows

PUBLIC = "74401795299e7be1654b8dd0f72a8b41ab0f639e"
DEBUG = "ed8c014eb632e6b634c82e96bd89d0b8393fccacb0bc79de19a21d078dcbf407"
RECIPES = "eec693188fb0d5a6ed121f8e142b7135f4512dabaea9acd8557ecdc0bbd9215d"
CATEGORIES = ("gui-libs/", "x11-misc/", "x11-wm/")


def indexes(root):
    listing = lib.download(
        f"https://huggingface.co/api/datasets/kheavey/gentoo-linker-corpus/revision/{PUBLIC}",
        root / "info",
    )
    shards = [x["rfilename"] for x in json.loads(listing.read_text())["siblings"]
              if x["rfilename"].startswith("gentoo-debug/")
              and x["rfilename"].endswith("/invocations.parquet")]
    if len(shards) != 399 or any(".." in Path(p).parts for p in shards):
        raise ValueError("unexpected debug inventory")

    def fetch(name):
        return lib.download(f"{lib.HF}/resolve/{PUBLIC}/{name}", root / name)

    with ThreadPoolExecutor(8) as pool:
        list(pool.map(fetch, ["invocations.parquet", "packages.parquet", *shards]))
    check_set(root, shards, DEBUG)
    lib.download(sources.BASE + "sources.parquet", root / "sources.parquet")
    for path, sha in PINS.items():
        sources.verify(root / Path(path).name, sha, None, path)
    return shards


def gap(release, debug, indexed):
    candidates = {r["cpv"] for r in release if r["cpv"].startswith(CATEGORIES)}
    remaining = candidates - {r["cpv"] for r in debug if r["exit"] == 0}
    missing = remaining - {r["cpv"] for r in indexed}
    print("category release debug indexed gap")
    for prefix in CATEGORIES:
        print(prefix, *(sum(c.startswith(prefix) for c in group) for group in
                        (candidates, candidates - remaining, remaining - missing, missing)))
    return sorted(missing)


def recipes(root, packages):
    tree = lib.download(f"https://codeload.github.com/gentoo/gentoo/tar.gz/{lib.TREE}",
                        root / "tree.tgz")
    paths = {}
    for row in packages:
        if row["tree_commit"] != lib.TREE:
            raise ValueError(row["cpv"])
        cp = Path(row["cp"])
        recipe = cp / (Path(row["cpv"]).name + ".ebuild")
        paths[cp] = [recipe, cp / "Manifest"]
    with tarfile.open(tree) as archive:
        for entry in archive:
            if not entry.isfile():
                continue
            path = Path(entry.name).relative_to("gentoo-" + lib.TREE)
            cp = Path(*path.parts[:2])
            if cp not in paths or ".." in path.parts:
                continue
            if path.name == "metadata.xml" or "files" in path.parts[2:]:
                paths[cp].append(path)
            elif path not in paths[cp]:
                continue
            target = root / "recipes" / path
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(archive.extractfile(entry).read())
    check_set(root / "recipes", [p for group in paths.values() for p in group], RECIPES)
    return paths


def stage(root, out, row, paths, items):
    cpv = row["cpv"]
    dest = out / cpv
    files = {}
    for path in paths:
        target = dest / "tree" / path
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(root / "recipes" / path, target)
        files[str(path)] = lib.digest(target)
    dist = dest / "build/distfiles"
    dist.mkdir(parents=True)
    archives = []
    for item in items:
        name = item["file"]
        shutil.copyfile(lib.cached(root, item["url"], name), dist / name)
        sources.verify(dist / name, item["sha256"], item["size"], name)
        archives.append(dict(item, cpv=cpv, license=row["license"]))
    pq.write_table(pa.Table.from_pylist(archives, schema=sources.SOURCE_SCHEMA),
                   dest / "sources.parquet")
    config = dict(cpv=cpv, use=row["use"], files=[a["file"] for a in archives],
                  ebuild="gentoo/" + str(paths[0]),
                  ebuild_sha256=files[str(paths[0])])
    record = dict(cpv=cpv, revision=lib.TREE, configurations=[config],
                  files=files, archives=archives)
    (dest / "recipe.json").write_text(json.dumps(record, indent=2) + "\n")
    return archives


def distfiles(cpv, recipe, manifest):
    package = re.sub(r"-r\d+$", "", Path(cpv).name)
    stem = {"compose-tables-1.8.14": "libX11-1.8.14",
            "wmii-3.9.2": "wmii+ixp-3.9.2"}.get(package, package)
    names = {stem + ext for ext in (".tar.gz", ".tar.xz", ".gh.tar.gz", ".tbz")}
    fields, = [line.split() for line in manifest.splitlines()
               if line.startswith("DIST ") and line.split()[1] in names]
    if "${P}.tar.gz.sig" in recipe:
        signature, = [line.split() for line in manifest.splitlines()
                      if line.startswith("DIST " + fields[1] + ".sig ")]
        return [fields, signature]
    return [fields]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    root, out = args.cache, args.out
    shards = indexes(root)
    debug = (r for p in shards for r in rows(root / p, "cpv exit"))
    indexed = rows(root / "sources.parquet", "cpv file sha256 size")
    missing = gap(rows(root / "invocations.parquet", "cpv"), debug, indexed)
    shared = {Path(r["file"]).name: r for r in indexed}
    columns = "cpv cp license restrict tree_commit use"
    packages = {r["cpv"]: r for r in rows(root / "packages.parquet", columns)}
    paths = recipes(root, [packages[c] for c in missing])
    out.mkdir(parents=True)

    def recover(cpv):
        row = packages[cpv]
        files = paths[Path(row["cp"])]
        recipe, manifest = (root / "recipes" / p for p in files[:2])
        text = recipe.read_text()
        if lib.restricted(row, text):
            return dict(cpv=cpv, status="restricted", reason="release or recipe RESTRICT")
        plan = distfiles(cpv, text, manifest.read_text())
        items = [lib.archive(root, fields[1], shared, fields) for fields in plan]
        status = lib.status(items)
        if status != "resolved":
            return dict(cpv=cpv, status=status, attempts=items)
        return dict(cpv=cpv, status="staged", archives=stage(root, out, row, files, items))

    with ThreadPoolExecutor(8) as pool:
        report = list(pool.map(recover, missing))
    (out / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    verified = [a for r in report for a in r.get("archives", [])]
    pq.write_table(pa.Table.from_pylist(verified, schema=sources.SOURCE_SCHEMA),
                   out / "sources.parquet")
    print(Counter(r["status"] for r in report))
    return int(any(r["status"] != "staged" for r in report))


if __name__ == "__main__":
    raise SystemExit(main())
