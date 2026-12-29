"""Reconstruct exact source rows for four categories in the December 30 corpus."""

import argparse
import json
import re
import shutil
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import pyarrow as pa
import pyarrow.parquet as pq

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from Haskell.resolve import INPUTS, recipes, sha
from Libraries.resolve import HF, SCHEMA, SOURCES, TREE, archive, cached, digest, download, names_for, restricted, status
from OCaml.resolve import check_set, rows

PUBLIC = "74401795299e7be1654b8dd0f72a8b41ab0f639e"
PILOT = "gentoo-debug/recovery-20261230/w001/part-01"
CATEGORIES = ("media-sound/", "media-video/", "dev-games/", "app-emulation/")
DEBUG = "ed8c014eb632e6b634c82e96bd89d0b8393fccacb0bc79de19a21d078dcbf407"


def gap(release, debug, sources):
    cpvs = {r["cpv"] for r in release if r["cpv"].startswith(CATEGORIES)}
    remaining = cpvs - {r["cpv"] for r in debug if r["exit"] == 0}
    missing = remaining - {r["cpv"] for r in sources}
    print(f"release={len(cpvs)} debug={len(cpvs - remaining)} "
          f"indexed={len(remaining - missing)} gap={len(missing)}")
    return missing


def inventory(cache, pool):
    # The two root indexes are byte-identical to the earlier release.
    def public(name):
        return download(f"{HF}/resolve/{PUBLIC}/{name}", cache / name)

    for name in ("invocations.parquet", "packages.parquet", "sources.parquet", "tree.tgz"):
        url, expected = INPUTS["release.parquet" if name == "packages.parquet" else name]
        path = public(name) if name in ("invocations.parquet", "packages.parquet") else download(url, cache / name)
        if digest(path) != expected:
            raise ValueError(f"unexpected input {name}")

    listing = download(f"https://huggingface.co/api/datasets/kheavey/gentoo-linker-corpus/revision/{PUBLIC}",
                       cache / "list.json")
    paths = [r["rfilename"] for r in json.loads(listing.read_text())["siblings"]
             if re.fullmatch(r"gentoo-debug/(?:[\w-]+/)+invocations\.parquet", r["rfilename"])]
    if len(set(paths)) != 399 or PILOT + "/invocations.parquet" not in paths:
        raise ValueError("unexpected debug inventory")
    shards = list(pool.map(public, paths))
    check_set(cache, paths, DEBUG)
    if pq.read_schema(public(PILOT + "/sources.parquet")) != SCHEMA:
        raise ValueError("unexpected pilot schema")
    debug = (r for p in shards for r in rows(p, "cpv exit"))
    sources = rows(cache / "sources.parquet", "cpv file size sha256")
    missing = gap(rows(cache / "invocations.parquet", "cpv"), debug, sources)
    packages = [r for r in rows(cache / "packages.parquet", "cpv cp tree_commit use restrict license")
                if r["cpv"] in missing]
    if (len(packages) != len(missing) or {r["cpv"] for r in packages} != missing
            or any(r["tree_commit"] != TREE for r in packages)):
        raise ValueError("missing, duplicate or unpinned recipe")
    return sorted(packages, key=lambda r: r["cpv"]), {Path(r["file"]).name: r for r in sources}


def stage(out, cache, row, files, items):
    cpv = row["cpv"]
    directory = row["cp"] + "/"
    recipe = directory + Path(cpv).name + ".ebuild"
    dest = out / cpv
    hashes = {}
    for name, data in files.items():
        if name in (recipe, directory + "Manifest", directory + "metadata.xml") or name.startswith(directory + "files/"):
            target = dest / "tree" / name
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
            hashes[name] = sha(data)
    dist = dest / "build/distfiles"
    dist.mkdir(parents=True)
    for item in items:
        name = item["file"]
        shutil.copyfile(cached(cache, item["url"], name), dist / name)
    config = dict(row, ebuild=recipe, ebuild_sha256=hashes[recipe], files=[i["file"] for i in items])
    record = dict(cpv=cpv, revision=PUBLIC, source_revision=SOURCES, configurations=[config],
                  files=hashes, archives=items)
    (dest / "recipe.json").write_text(json.dumps(record, indent=2) + "\n")
    pq.write_table(pa.Table.from_pylist(items, schema=SCHEMA), dest / "sources.parquet")


# Complete filename overrides for the reviewed tree. Other packages use P.tar.gz.
OVERRIDES = {
    "app-emulation/dxvk-3.1.1": ["dxvk-3.1.1.tar.xz", "setup_dxvk.sh"],
    "app-emulation/spice-protocol-0.14.5": ["spice-protocol-0.14.5.tar.xz"],
    "app-emulation/virtiofsd-1.13.2": ["virtiofsd-v1.13.2.tar.bz2"],
    "dev-games/godot-4.8": ["godot-4.8-stable.tar.xz"],
    "dev-games/ogre-14.6.3": ["ogre-14.6.3.tar.gz", "imgui-1.92.9b.tar.gz"],
    "media-sound/dbmeasure-0.0.20100217": ["dbmeasure-0.0.20100217-ed8105083ab72f9afac9d18b7563fbc3d6c1c925.tar.gz"],
    "media-sound/pianobar-2022.04.01-r1": ["pianobar-2022.04.01.tar.bz2"],
    "media-sound/qastools-1.4.0": ["qastools-v1.4.0.tar.bz2"],
    "media-video/mkclean-0.8.10-r1": ["mkclean-0.8.10.tar.bz2"],
    "media-video/rav1e-0.8.1": ["rav1e-0.8.1.tar.gz", "rav1e-0.8.1-crates.tar.xz"],
    "media-video/srs-6.0.195": ["srs-6.0-r3.tar.gz"],
    "media-video/videotrans-1.6.1-r2": ["videotrans-1.6.1.tar.bz2"],
}


def select(row, recipe):
    cpv = row["cpv"]
    if cpv == "app-emulation/xtrs-4.9d_p20250819" and "ls-dos" not in row["use"].split():
        # Only the two excluded LS-DOS files are conditional on this flag.
        recipe = recipe.replace('RESTRICT="ls-dos? ( bindist )"', "")
    if restricted(row, recipe):
        return []
    if cpv.startswith("app-emulation/hercules-sdl-"):
        commit = re.search(r'^COMMIT="([0-9a-f]{40})"$', recipe, re.M)[1]
        return [f"{Path(row['cp']).name}-{commit}.tar.gz"]
    names = list(names_for(cpv, OVERRIDES))
    if "CARGO_CRATE_URIS" in recipe:
        crates = re.search(r'^CRATES="([^"]*)"', recipe, re.M)[1].split()
        for crate in crates:
            if not re.fullmatch(r"[\w-]+@[\w.+-]+", crate):
                raise ValueError(f"unexpected crate {crate}")
            names.append(crate.replace("@", "-") + ".crate")
    return names


def resolve(cache, out, pool):
    packages, shared = inventory(cache, pool)
    files = recipes(cache / "tree.tgz", packages)
    plans, jobs = {}, {}
    for row in packages:
        cpv = row["cpv"]
        directory = row["cp"] + "/"
        recipe = files[directory + Path(cpv).name + ".ebuild"].decode()
        names = plans[cpv] = select(row, recipe)
        manifest = files[directory + "Manifest"].decode().splitlines()
        for name in names:
            fields, = [line.split() for line in manifest if line.startswith(f"DIST {name} ")]
            if jobs.setdefault(name, fields) != fields:
                raise ValueError(f"conflicting Manifests for {name}")

    def fetch(name):
        return archive(cache, name, shared, jobs[name])

    results = dict(zip(jobs, pool.map(fetch, jobs)))
    report, sources = [], []
    for row in packages:
        cpv = row["cpv"]
        items = [results[n] for n in plans[cpv]]
        state = status(items) if items else "restricted"
        if state == "resolved":
            items = [dict(cpv=cpv, license=row["license"], **i) for i in items]
            stage(out, cache, row, files, items)
            sources.extend(items)
            state = "staged"
        print(state, cpv, len(items))
        report.append(dict(cpv=cpv, status=state, archives=items))
    (out / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    pq.write_table(pa.Table.from_pylist(sources, schema=SCHEMA), out / "sources.parquet")
    counts = Counter(r["status"] for r in report)
    print(dict(counts), len(sources), "verified rows")
    return int(counts["staged"] != len(packages))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    args.out.mkdir(parents=True)
    with ThreadPoolExecutor(8) as pool:
        raise SystemExit(resolve(args.cache, args.out, pool))
