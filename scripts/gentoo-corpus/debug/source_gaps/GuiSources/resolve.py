"""Stage reviewed exact source gaps for five Gentoo categories."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import shutil
import sys

import pyarrow as pa
import pyarrow.parquet as pq

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from Haskell.resolve import INPUTS, TREE, recipes, sha
from Libraries.resolve import HF, SCHEMA, SOURCES, archive, cached, digest, download, restricted, status

REV = "74401795299e7be1654b8dd0f72a8b41ab0f639e"
CATEGORIES = ("app-editors/", "gui-apps/", "x11-apps/", "media-fonts/", "app-arch/")
DEBUG_HASH = "07aa4ff58dd08588c931b8fa1bf76df902cc5d6e605f1ebf05c5c0923eaad463"


def gap(release, debug, sources):
    selected = {cpv for cpv in release if cpv.startswith(CATEGORIES)}
    done = {r["cpv"] for r in debug if r["build_ok"] and r["bfd_exit"] == 0 and r["cases"] > 0}
    remaining = selected - done
    missing = remaining - {r["cpv"] for r in sources}
    print(f"release={len(selected)} debug={len(selected - remaining)} "
          f"indexed={len(remaining - missing)} gap={len(missing)}")
    return missing


def inventory(cache, pool):
    base = f"{HF}/resolve/{REV}/"
    # These release inputs are byte-identical to the Haskell resolver's pins.
    for name, key in (("invocations.parquet", "invocations.parquet"), ("packages.parquet", "release.parquet"),
                      ("sources.parquet", "sources.parquet"), ("tree.tar.gz", "tree.tgz")):
        url, expected = INPUTS[key]
        if key in ("invocations.parquet", "release.parquet"):
            url = base + name
        if digest(download(url, cache / name)) != expected:
            raise ValueError(f"bad input {name}")
    listing = download(f"https://huggingface.co/api/datasets/kheavey/gentoo-linker-corpus/revision/{REV}",
                       cache / "info")
    names = sorted(x["rfilename"] for x in json.loads(listing.read_text())["siblings"]
                   if re.fullmatch(r"gentoo-debug/(?:[\w-]+/)+packages\.parquet", x["rfilename"]))
    paths = list(pool.map(lambda name: download(base + name, cache / name), names))
    sums = "".join(f"{name}:{digest(path)}\n" for name, path in zip(names, paths))
    if sha(sums.encode()) != DEBUG_HASH:
        raise ValueError("incomplete or corrupt debug package tables")
    debug = pq.read_table(paths, columns=["cpv", "build_ok", "bfd_exit", "cases"]).to_pylist()
    release = pq.read_table(cache / "invocations.parquet", columns=["cpv"])["cpv"].to_pylist()
    sources = pq.read_table(cache / "sources.parquet").to_pylist()
    missing = gap(release, debug, sources)
    cols = ["cpv", "cp", "license", "restrict", "use", "tree_commit"]
    rows = [r for r in pq.read_table(cache / "packages.parquet", columns=cols).to_pylist()
            if r["cpv"] in missing]
    if (len(rows) != len(missing) or {r["cpv"] for r in rows} != missing
            or any(r["tree_commit"] != TREE for r in rows)):
        raise ValueError("unexpected release metadata")
    return sorted(rows, key=lambda r: r["cpv"]), {Path(r["file"]).name: r for r in sources}


def ebuild(row):
    return row["cp"] + "/" + row["cpv"].split("/")[1] + ".ebuild"


def stage(cache, out, row, files, items):
    cpv = row["cpv"]
    dest = out / cpv
    dist = dest / "build/distfiles"
    dist.mkdir(parents=True)
    hashes = {}
    directory = row["cp"] + "/"
    for name, data in files.items():
        if name in (ebuild(row), directory + "Manifest", directory + "metadata.xml") or name.startswith(
                directory + "files/"):
            path = dest / "tree" / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
            hashes[name] = sha(data)
    archives = []
    for item in items:
        name = item["file"]
        shutil.copyfile(cached(cache, item["url"], name), dist / name)
        archives.append(dict(cpv=cpv, license=row["license"], **item))
    config = dict(row, ebuild=ebuild(row), ebuild_sha256=hashes[ebuild(row)],
                  files=[a["file"] for a in archives])
    record = dict(cpv=cpv, revision=REV, source_revision=SOURCES,
                  configurations=[config], files=hashes, archives=archives)
    (dest / "recipe.json").write_text(json.dumps(record, indent=2) + "\n")
    pq.write_table(pa.Table.from_pylist(archives, schema=SCHEMA), dest / "sources.parquet")
    return archives


def plans(rows, files, mapping):
    if mapping.keys() != {r["cpv"] for r in rows}:
        raise ValueError("gap differs from reviewed CPVs")
    jobs = {}
    selected = {}
    for row in rows:
        cpv = row["cpv"]
        if restricted(row, files[ebuild(row)].decode()):
            continue
        if {"test", "verify-sig"} & set(row["use"].split()):
            raise ValueError(f"unreviewed USE for {cpv}")
        lines = files[row["cp"] + "/Manifest"].decode().splitlines()
        for name in mapping[cpv]:
            fields, = [line.split() for line in lines if line.startswith(f"DIST {name} ")]
            if jobs.setdefault(name, fields) != fields:
                raise ValueError(f"conflicting Manifests for {name}")
        selected[cpv] = mapping[cpv]
    return selected, jobs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    cache, out = args.cache, args.out
    out.mkdir(parents=True)
    mapping = Path(__file__).with_name("archives.txt")
    if digest(mapping) != "a1d6a5079da3dd0890b85b463eb42353712eb87f20868f3fa39c1a80e195a41c":
        raise ValueError("changed archive selection")
    with ThreadPoolExecutor(8) as pool:
        rows, shared = inventory(cache, pool)
        files = recipes(cache / "tree.tar.gz", rows)
        selected, jobs = plans(rows, files, {
            cpv: names for cpv, *names in map(str.split, mapping.read_text().splitlines())
        })

        def fetch(name):
            return archive(cache, name, shared, jobs[name])

        results = dict(zip(jobs, pool.map(fetch, jobs)))
    report = []
    sources = []
    for row in rows:
        cpv = row["cpv"]
        items = [results[n] for n in selected.get(cpv, [])]
        state = status(items) if cpv in selected else "restricted"
        if state == "resolved":
            sources.extend(stage(cache, out, row, files, items))
            state = "staged"
        print(state, cpv)
        report.append(dict(cpv=cpv, status=state, archives=items))
    (out / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    pq.write_table(pa.Table.from_pylist(sources, schema=SCHEMA), out / "sources.parquet")
    counts = Counter(r["status"] for r in report)
    print(dict(counts), len(sources), "verified rows")
    return int(counts["staged"] != len(rows))


if __name__ == "__main__":
    raise SystemExit(main())
