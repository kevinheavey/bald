"""Recover exact release sources for the four reviewed system categories."""

import argparse
import hashlib
import json
import shutil
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from urllib.parse import quote

import pyarrow as pa
import pyarrow.parquet as pq

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from source_gaps.Haskell import resolve as snapshot
from source_gaps.Libraries import resolve as lib

REV = "74401795299e7be1654b8dd0f72a8b41ab0f639e"
DEBUG = "51a9e0319ffde84b42b1c3d69bbe2b5962996fd34a2ffd739bb1f39edea1a49e"
CATEGORIES = ("sys-cluster/", "sys-apps/", "sys-fs/", "sys-libs/")


def gap(release, debug, sources, configs):
    candidates = {c for c in release if c.startswith(CATEGORIES)}
    done = {r["cpv"] for r in debug if r["build_ok"] and r["bfd_exit"] == 0 and r["cases"] > 0}
    remaining = candidates - done
    absent = remaining - {r["cpv"] for r in sources}
    no_distfiles = {r["cpv"] for r in configs if r["files"] == []}
    missing = absent - no_distfiles
    print(
        f"release={len(candidates)} debug={len(candidates & done)} "
        f"indexed={len(remaining - absent)} no-distfiles={len(absent - missing)} "
        f"missing={len(missing)}"
    )
    return missing


def inputs(cache):
    listing = lib.download(
        f"https://huggingface.co/api/datasets/{snapshot.DATA}/revision/{REV}", cache / "info"
    )
    names = sorted(
        (
            r["rfilename"]
            for r in json.loads(listing.read_bytes())["siblings"]
            if r["rfilename"].startswith("gentoo-debug/")
            and r["rfilename"].endswith("/packages.parquet")
        ),
        key=Path,
    )
    if len(names) != 399 or any(".." in Path(p).parts for p in names):
        raise ValueError("unexpected debug inventory")

    def public(name):
        return lib.download(f"{lib.HF}/resolve/{REV}/{quote(name)}", cache / "data/info" / name)

    with ThreadPoolExecutor(8) as pool:
        paths = list(pool.map(public, names))
    fingerprint = hashlib.sha256()
    for name, path in zip(names, paths, strict=True):
        fingerprint.update(name.encode() + bytes.fromhex(lib.digest(path)))
    if fingerprint.hexdigest() != DEBUG:
        raise ValueError("debug metadata mismatch")

    # These release tables are unchanged from the Haskell resolver's pins.
    def checked(key, path, url=None):
        original, expected = snapshot.INPUTS[key]
        if lib.digest(lib.download(url or original, path)) != expected:
            raise ValueError(f"bad digest for {key}")
        return path

    base = f"{lib.HF}/resolve/{REV}/"
    inv = checked(
        "invocations.parquet", cache / "data/info/invocations.parquet", base + "invocations.parquet"
    )
    pkg = checked(
        "release.parquet", cache / "data/info/packages.parquet", base + "packages.parquet"
    )
    src = checked("sources.parquet", cache / "data/si/sources.parquet")
    tree = checked("tree.tgz", cache / "tree.tar.gz")
    configs = lib.download(snapshot.INDEX + "configurations.parquet", cache / "configs")
    if lib.digest(configs) != "2f86eeb062d831007f9f3ba6cd129f72691986908936dfe891e9d452863756e1":
        raise ValueError("configuration index mismatch")
    sources = pq.read_table(src).to_pylist()
    debug = pq.read_table(paths, columns=["cpv", "build_ok", "bfd_exit", "cases"]).to_pylist()
    missing = gap(
        pq.read_table(inv, columns=["cpv"])[0].to_pylist(),
        debug,
        sources,
        pq.read_table(configs, columns=["cpv", "files"]).to_pylist(),
    )
    columns = ["cpv", "cp", "use", "license", "restrict", "tree_commit"]
    rows = [r for r in pq.read_table(pkg, columns=columns).to_pylist() if r["cpv"] in missing]
    if Counter(r["cpv"] for r in rows) != Counter(missing) or any(
        r["tree_commit"] != lib.TREE for r in rows
    ):
        raise ValueError("missing, ambiguous or unpinned recipe")
    return rows, snapshot.recipes(tree, rows), {Path(r["file"]).name: r for r in sources}


def ebuild(row):
    return row["cp"] + "/" + row["cpv"].split("/")[1] + ".ebuild"


def stage(cache, out, row, files, archives):
    dest = out / row["cpv"]
    dist = dest / "build/distfiles"
    dist.mkdir(parents=True)
    for item in archives:
        name = item["file"]
        shutil.copyfile(lib.cached(cache, item["url"], name), dist / name)
    hashes = {}
    prefix = row["cp"] + "/"
    for name, data in files.items():
        if name in (ebuild(row), prefix + "Manifest", prefix + "metadata.xml") or name.startswith(
            prefix + "files/"
        ):
            path = dest / "tree" / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
            hashes[name] = snapshot.sha(data)
    config = dict(
        row,
        ebuild=ebuild(row),
        ebuild_sha256=hashes[ebuild(row)],
        files=[a["file"] for a in archives],
    )
    record = dict(
        cpv=row["cpv"],
        revision=REV,
        source_revision=lib.SOURCES,
        configurations=[config],
        files=hashes,
        archives=archives,
    )
    (dest / "recipe.json").write_text(json.dumps(record, indent=2) + "\n")
    pq.write_table(pa.Table.from_pylist(archives, schema=lib.SCHEMA), dest / "sources.parquet")


def plan(row, files, names):
    recipe = files[ebuild(row)].decode()
    if lib.restricted(row, recipe):
        raise lib.Restricted(row["cpv"])
    # Only literal name@version lists occur in these pinned ebuilds.
    # Both uutils recipes have an empty list and a separate bundle.
    if "CRATES=" in recipe:
        crates = recipe.split('CRATES="', 1)[1].split('"', 1)[0].split()
        names = names + [c.replace("@", "-") + ".crate" for c in crates]
    if not names or len(set(names)) != len(names):
        raise ValueError("empty or duplicate plan")
    manifest = files[row["cp"] + "/Manifest"].decode().splitlines()
    jobs = {}
    for name in names:
        if Path(name).name != name or name in (".", ".."):
            raise ValueError("invalid filename")
        (fields,) = [line.split() for line in manifest if line.startswith(f"DIST {name} ")]
        jobs[name] = fields
    return jobs


def run(cache, out):
    rows, files, shared = inputs(cache)
    lines = Path(__file__).with_name("archives.txt").read_text().splitlines()
    reviewed = {key: names for key, *names in map(str.split, lines)}
    if len(reviewed) != len(lines) or reviewed.keys() != {r["cpv"] for r in rows}:
        raise ValueError("unexpected gap")
    plans = {}
    jobs = {}
    for row in rows:
        cpv = row["cpv"]
        try:
            plans[cpv] = plan(row, files, reviewed[cpv])
        except lib.Restricted:
            continue
        for name, fields in plans[cpv].items():
            if jobs.setdefault(name, fields) != fields:
                raise ValueError(f"conflicting manifests for {name}")

    def fetch(name):
        return lib.archive(cache, name, shared, jobs[name])

    print(len(jobs), "distinct downloads", flush=True)
    with ThreadPoolExecutor(10) as pool:
        results = dict(zip(jobs, pool.map(fetch, jobs)))
    out.mkdir(parents=True)
    report = []
    sources = []
    for row in rows:
        cpv = row["cpv"]
        items = [results[n] for n in plans.get(cpv, {})]
        state = "restricted"
        if cpv in plans:
            state = lib.status(items)
        report.append(dict(cpv=cpv, status=state, archives=items))
        if state == "resolved":
            archives = [dict(cpv=cpv, license=row["license"], **a) for a in items]
            stage(cache, out, row, files, archives)
            sources.extend(archives)
        print(state, cpv, len(items))
    (out / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    pq.write_table(pa.Table.from_pylist(sources, schema=lib.SCHEMA), out / "sources.parquet")
    print(len(sources), "verified rows")
    return int(any(r["status"] != "resolved" for r in report))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    raise SystemExit(run(args.cache, args.out))
