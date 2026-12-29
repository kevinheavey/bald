"""Recover audited Networks source gaps without evaluating ebuilds."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import shutil
import sys
import tarfile
import tempfile

import pyarrow as pa
import pyarrow.parquet as pq

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from sources import SOURCE_SCHEMA
from source_gaps.Libraries import resolve as lib
from source_gaps.OCaml.resolve import PINS, check_set, rows

PUBLIC = "74401795299e7be1654b8dd0f72a8b41ab0f639e"
DEBUG = "ed8c014eb632e6b634c82e96bd89d0b8393fccacb0bc79de19a21d078dcbf407"
CATEGORIES = ("net-libs/", "net-dns/", "net-mail/")


def gap(release, debug, indexed):
    done = {row["cpv"] for row in debug if row["exit"] == 0}
    missing = set()
    for category in CATEGORIES:
        cpvs = {cpv for cpv in release if cpv.startswith(category)}
        remaining = cpvs - done
        print(category, "release", len(cpvs), "debug", len(cpvs & done),
              "indexed", len(remaining & indexed), "gap", len(remaining - indexed))
        missing.update(remaining - indexed)
    return sorted(missing)


def inventory(cache):
    api = "https://huggingface.co/api/datasets/kheavey/gentoo-linker-corpus"
    info = lib.download(f"{api}/revision/{PUBLIC}", cache / "listing.json")
    shards = [r["rfilename"] for r in json.loads(info.read_text())["siblings"]
              if r["rfilename"].startswith("gentoo-debug/")
              and r["rfilename"].endswith("/invocations.parquet")]
    if len(shards) != 399 or any(".." in Path(p).parts for p in shards):
        raise ValueError("unexpected debug inventory")

    def fetch(name):
        return lib.download(f"{lib.HF}/resolve/{PUBLIC}/{name}", cache / name)

    with ThreadPoolExecutor(8) as pool:
        list(pool.map(fetch, ["invocations.parquet", "packages.parquet", *shards]))
    lib.download(f"{lib.HF}-sources/resolve/{lib.SOURCES}/sources.parquet",
                 cache / "sources.parquet")
    for name, expected in PINS.items():
        if lib.digest(cache / Path(name).name) != expected:
            raise ValueError(f"bad index {name}")
    check_set(cache, shards, DEBUG)
    sources = rows(cache / "sources.parquet", "cpv file size sha256")
    release = pq.read_table(cache / "invocations.parquet", columns=["cpv"])
    debug = (r for p in shards for r in rows(cache / p, "cpv exit"))
    missing = gap(set(release["cpv"].to_pylist()), debug, {r["cpv"] for r in sources})
    packages = {r["cpv"]: r for r in rows(cache / "packages.parquet",
                                           "cpv cp use license restrict tree_commit")}
    return [packages[c] for c in missing], {Path(r["file"]).name: r for r in sources}


def recipes(cache, packages):
    wanted = {}
    for row in packages:
        if row["tree_commit"] != lib.TREE:
            raise ValueError(row["cpv"])
        wanted[row["cp"]] = row["cpv"].split("/")[1] + ".ebuild"
    tree = lib.download(f"https://codeload.github.com/gentoo/gentoo/tar.gz/{lib.TREE}",
                        cache / "gentoo.tar.gz")
    paths = []
    with tarfile.open(tree, "r|gz") as archive:
        for entry in archive:
            if not entry.isfile():
                continue
            path = Path(entry.name).relative_to(f"gentoo-{lib.TREE}")
            cp = str(Path(*path.parts[:2]))
            if cp not in wanted or ".." in path.parts or len(path.parts) < 3:
                continue
            if path.parts[2] in (wanted[cp], "Manifest", "metadata.xml", "files"):
                target = cache / path
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(archive.extractfile(entry).read())
                paths.append(path)
    check_set(cache, paths, RECIPES)
    return paths


RECIPES = "be80579e89c409696e3b6ca4f7f3606489a24dc6a5d3378dc7bb8c1ff089272e"


def select(row, recipe, manifest):
    if lib.restricted(row, recipe):
        return {}
    cp = row["cp"]
    fields = {line.split()[1]: line.split() for line in manifest.splitlines()
              if line.startswith("DIST ")}
    # Only these audited Manifests contain exactly the active downloads.
    if cp in {"net-dns/djbdns", "net-libs/c-client", "net-libs/google-cloud-cpp",
              "net-libs/libdom", "net-libs/libnet", "net-libs/lwip",
              "net-mail/dot-forward", "net-mail/safecat"}:
        return fields
    if cp == "net-libs/quiche":
        crates = recipe.split('CRATES="', 1)[1].split('"', 1)[0].split()
        names = [token.replace("${PN}@${PV}", "quiche@0.30.0").replace("@", "-")
                 + ".crate" for token in crates]
    elif cp == "net-libs/grpc":
        names = ["grpc-1.85.1.gh.tar.gz",
                 "grpc-proto-dd549fc4ed04b60b0fdd3866b82ef0a7c87c6e4f.tar.gz"]
    elif len(fields) == 1:
        return fields
    else:
        base = re.sub(r"-r[0-9]+$", "", row["cpv"].split("/")[1])
        base = {"net-libs/canlock": "lib" + base,
                "net-libs/libhackrf": base.removeprefix("lib"),
                "net-libs/llhttp": base.replace("llhttp-", "llhttp-release-v"),
                "net-libs/nodejs": base.replace("nodejs-", "node-v")}.get(cp, base)
        name, = [base + suffix for suffix in (".tar.gz", ".tar.bz2", ".tar.xz")
                 if base + suffix in fields]
        names = [name]
    return {name: fields[name] for name in names}


def resolve(cache, out, row, paths, shared, pool):
    cpv = row["cpv"]
    cp = Path(row["cp"])
    ebuild = cp / (cpv.split("/")[1] + ".ebuild")
    manifest = cp / "Manifest"
    plan = select(row, (cache / ebuild).read_text(), (cache / manifest).read_text())
    if not plan:
        return dict(cpv=cpv, status="restricted", reason="package or recipe restriction")

    def fetch(name):
        return lib.archive(cache, name, shared, plan[name])

    items = list(pool.map(fetch, plan))
    state = lib.status(items)
    if state != "resolved":
        return dict(cpv=cpv, status=state, errors=[i for i in items if "errors" in i])
    archives = [dict(cpv=cpv, license=row["license"], **item) for item in items]
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        stage(cache, Path(tmp), row, paths, ebuild, manifest, archives)
        (out / cp.parent).mkdir(exist_ok=True)
        (Path(tmp) / cpv).rename(out / cpv)
    return dict(cpv=cpv, status="staged", archives=len(items), configurations=1)


def stage(cache, root, row, paths, ebuild, manifest, archives):
    cpv, cp = row["cpv"], ebuild.parent
    lib.stage(cache, root, row, [cache / ebuild, cache / manifest], archives)
    dest = root / cpv
    record = dest / "recipe.json"
    data = json.loads(record.read_text())
    for path in paths:
        if cp in path.parents and path not in (ebuild, manifest):
            target = dest / "tree" / path
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(cache / path, target)
            data["files"][str(path)] = lib.digest(target)
    config = dict(cpv=cpv, use=row["use"], ebuild="gentoo/" + str(ebuild),
                  ebuild_sha256=data["files"][str(ebuild)], files=[item["file"] for item in archives])
    data.update(revision=lib.TREE, configurations=[config])
    record.write_text(json.dumps(data, indent=2) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    cache, out = args.cache, args.out
    out.mkdir(parents=True)
    packages, shared = inventory(cache)
    paths = recipes(cache, packages)

    def recover(row):
        return resolve(cache, out, row, paths, shared, pool)

    with ThreadPoolExecutor(8) as pool, ThreadPoolExecutor(8) as workers:
        report = list(workers.map(recover, packages))
    for result in report:
        print(result["cpv"], result["status"])
    tables = [pq.read_table(out / r["cpv"] / "sources.parquet")
              for r in report if r["status"] == "staged"]
    table = pa.concat_tables(tables) if tables else SOURCE_SCHEMA.empty_table()
    pq.write_table(table, out / "sources.parquet")
    (out / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(Counter(r["status"] for r in report), table.num_rows, "verified rows")
    return int(len(tables) != len(report))


if __name__ == "__main__":
    raise SystemExit(main())
