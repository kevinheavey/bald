"""Stage the reviewed build and language source gaps without running ebuilds."""

import argparse
import json
import shutil
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import pyarrow as pa
import pyarrow.parquet as pq

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from Haskell.resolve import INPUTS, recipes, sha
from Libraries.resolve import (
    HF,
    SCHEMA,
    SOURCES,
    TREE,
    archive,
    cached,
    restricted,
    status,
)
from OCaml.resolve import PINS, check_set, rows
from Python.python_gap import DATASET, fetch

PUBLIC = "74401795299e7be1654b8dd0f72a8b41ab0f639e"
DEBUG = "ed8c014eb632e6b634c82e96bd89d0b8393fccacb0bc79de19a21d078dcbf407"
CATEGORIES = (
    "dev-perl/",
    "dev-java/",
    "dev-tcltk/",
    "dev-build/",
    "dev-vcs/",
    "dev-scheme/",
)


def gap(release, debug, sources):
    candidates = {c for c in release if c.startswith(CATEGORIES)}
    remaining = candidates - {r["cpv"] for r in debug if r["exit"] == 0}
    missing = remaining - {r["cpv"] for r in sources}
    print(
        f"release={len(candidates)} debug={len(candidates - remaining)} "
        f"indexed={len(remaining - missing)} gap={len(missing)}"
    )
    return sorted(missing)


def inventory(cache, pool):
    base = f"{HF}/resolve/{PUBLIC}/"
    listing = fetch(
        f"https://huggingface.co/api/datasets/{DATASET}/revision/{PUBLIC}",
        cache / "idx.json",
    )
    paths = [
        Path(item["rfilename"])
        for item in json.loads(listing.read_bytes())["siblings"]
        if item["rfilename"].startswith("gentoo-debug/")
        and item["rfilename"].endswith("/invocations.parquet")
    ]
    if len(set(paths)) != 399 or any(".." in p.parts for p in paths):
        raise ValueError("unexpected debug inventory")
    list(pool.map(lambda p: fetch(base + str(p), cache / p), paths))
    check_set(cache, paths, DEBUG)

    # These root tables are byte-identical to the OCaml resolver's pins.
    for name in ("invocations.parquet", "packages.parquet"):
        fetch(base + name, cache / name, PINS[name])
    src = fetch(
        f"{HF}-sources/resolve/{SOURCES}/sources.parquet",
        cache / "sources.parquet",
        PINS["src/sources.parquet"],
    )
    sources = pq.read_table(src).to_pylist()
    release = pq.read_table(cache / "invocations.parquet", columns=["cpv"])
    debug = (r for path in paths for r in rows(cache / path, "cpv exit"))
    missing = gap(release["cpv"].unique().to_pylist(), debug, sources)
    columns = "cpv cp use license restrict tree_commit"
    packages = {r["cpv"]: r for r in rows(cache / "packages.parquet", columns)}
    return [packages[c] for c in missing], {Path(r["file"]).name: r for r in sources}


def ebuild(row):
    return row["cp"] + "/" + row["cpv"].split("/")[1] + ".ebuild"


def plan(packages, files, mapping):
    if [row["cpv"] for row in packages] != list(mapping):
        raise ValueError("gap differs from reviewed CPVs")
    jobs = {}
    plans = {}
    for row in packages:
        cpv = row["cpv"]
        if row["tree_commit"] != TREE or {"test", "verify-sig", "minimal"} & set(
            row["use"].split()
        ):
            raise ValueError(f"unreviewed recipe or USE for {cpv}")
        if restricted(row, files[ebuild(row)].decode()):
            continue
        manifest = files[row["cp"] + "/Manifest"].decode().splitlines()
        names = mapping[cpv]
        if not names or len(names) != len(set(names)):
            raise ValueError(f"invalid archive list for {cpv}")
        for name in names:
            if Path(name).name != name or name == "..":
                raise ValueError(name)
            (fields,) = [
                line.split() for line in manifest if line.startswith(f"DIST {name} ")
            ]
            if jobs.setdefault(name, fields) != fields:
                raise ValueError(f"conflicting Manifests for {name}")
        plans[cpv] = names
    return plans, jobs


def stage(cache, out, row, files, archives):
    dest = out / row["cpv"]
    dist = dest / "build/distfiles"
    dist.mkdir(parents=True)
    for item in archives:
        name = item["file"]
        shutil.copyfile(cached(cache, item["url"], name), dist / name)
    hashes = {}
    directory = row["cp"] + "/"
    recipe = ebuild(row)
    for name, data in files.items():
        if name in (
            recipe,
            directory + "Manifest",
            directory + "metadata.xml",
        ) or name.startswith(directory + "files/"):
            target = dest / "tree" / name
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
            hashes[name] = sha(data)
    config = dict(
        row,
        ebuild=recipe,
        ebuild_sha256=hashes[recipe],
        files=[a["file"] for a in archives],
    )
    record = {
        "cpv": row["cpv"],
        "revision": PUBLIC,
        "source_revision": SOURCES,
        "configurations": [config],
        "files": hashes,
        "archives": archives,
    }
    (dest / "recipe.json").write_text(json.dumps(record, indent=2) + "\n")
    pq.write_table(
        pa.Table.from_pylist(archives, schema=SCHEMA), dest / "sources.parquet"
    )


def recover(cache, out, pool, packages, shared, files, mapping):
    plans, jobs = plan(packages, files, mapping)
    results = dict(
        zip(jobs, pool.map(lambda n: archive(cache, n, shared, jobs[n]), jobs))
    )
    report = []
    sources = []
    for row in packages:
        cpv = row["cpv"]
        items = [results[n] for n in plans.get(cpv, [])]
        state = status(items) if cpv in plans else "restricted"
        report.append({"cpv": cpv, "status": state, "archives": items})
        if state == "resolved":
            archives = [dict(cpv=cpv, license=row["license"], **item) for item in items]
            stage(cache, out, row, files, archives)
            sources.extend(archives)
        else:
            print(state, cpv)
    (out / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    pq.write_table(
        pa.Table.from_pylist(sources, schema=SCHEMA), out / "sources.parquet"
    )
    counts = Counter(r["status"] for r in report)
    print(dict(counts), len(sources), "verified rows")
    return int(counts["resolved"] != len(packages))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    args.out.mkdir(parents=True)
    with ThreadPoolExecutor(8) as pool:
        packages, shared = inventory(args.cache, pool)
        url, digest = INPUTS["tree.tgz"]
        tree = fetch(url, args.cache / "tree.tar.gz", digest)
        files = recipes(tree, packages)
        lines = Path(__file__).with_name("archives.txt").read_text().splitlines()
        mapping = {cpv: names for cpv, *names in map(str.split, lines)}
        if len(mapping) != len(lines):
            raise ValueError("duplicate CPV in archive mapping")
        return recover(args.cache, args.out, pool, packages, shared, files, mapping)


if __name__ == "__main__":
    raise SystemExit(main())
