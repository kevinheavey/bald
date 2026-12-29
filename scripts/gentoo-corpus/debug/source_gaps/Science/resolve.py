"""Recover exact sci-mathematics and sci-ml release distfiles without running ebuilds."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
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
CATEGORIES = ("sci-mathematics/", "sci-ml/")
DEBUG = "03881a07705d9b189fbf7c8742ccef7345451c243dccdc3f4fc0617b77bb9388"
RECIPES = "6cd2ece4bf04925df5546b18e3c6c4060cebfb411b1a8c3edc3de1b2106f137b"


def gap(release, debug, indexed):
    done = {r["cpv"] for r in debug if r["build_ok"] and r["cases"] > 0}
    result = []
    for prefix in CATEGORIES:
        candidates = {c for c in release if c.startswith(prefix)}
        remaining = candidates - done
        missing = remaining - indexed
        print(prefix, f"release={len(candidates)} debug={len(candidates - remaining)} "
              f"exact={len(remaining - missing)} gap={len(missing)}")
        result.extend(sorted(missing))
    return result


def inputs(cache):
    info = lib.download(
        f"https://huggingface.co/api/datasets/kheavey/gentoo-linker-corpus/revision/{PUBLIC}",
        cache / "info",
    )
    paths = [r["rfilename"] for r in json.loads(info.read_bytes())["siblings"]
             if r["rfilename"].startswith("gentoo-debug/")
             and r["rfilename"].endswith("/packages.parquet")]
    if len(paths) != 399 or any(".." in Path(p).parts for p in paths):
        raise ValueError("unexpected debug inventory")

    def public(name):
        return lib.download(f"{lib.HF}/resolve/{PUBLIC}/{name}", cache / name)

    with ThreadPoolExecutor(8) as pool:
        list(pool.map(public, paths))
    check_set(cache, paths, DEBUG)
    for name, digest in PINS.items():
        if name.startswith("src/"):
            path = lib.download(sources.BASE + "sources.parquet", cache / "sources.parquet")
        else:
            path = public(name)
        sources.verify(path, digest, None, name)
    release = pq.read_table(cache / "invocations.parquet", columns=["cpv"])["cpv"].unique()
    debug = (r for p in paths for r in rows(cache / p, "cpv build_ok cases"))
    index = rows(cache / "sources.parquet", "cpv file size sha256")
    missing = gap(release.to_pylist(), debug, {r["cpv"] for r in index})
    packages = rows(cache / "packages.parquet", "cpv cp use license tree_commit restrict")
    selected = {r["cpv"]: r for r in packages if r["cpv"] in missing}
    return [selected[c] for c in missing], {Path(r["file"]).name: r for r in index}


def recipes(cache, packages):
    selected = {}
    for row in packages:
        if row["tree_commit"] != lib.TREE:
            raise ValueError("wrong Gentoo revision")
        directory = Path(row["cp"])
        selected[directory] = [directory / (Path(row["cpv"]).name + ".ebuild"),
                               directory / "Manifest"]
    snapshot = lib.download(f"https://codeload.github.com/gentoo/gentoo/tar.gz/{lib.TREE}",
                            cache / "gentoo.tar.gz")
    with tarfile.open(snapshot) as archive:
        for entry in archive:
            if not entry.isfile() or not entry.name.startswith(f"gentoo-{lib.TREE}/sci-"):
                continue
            path = Path(entry.name).relative_to("gentoo-" + lib.TREE)
            directory = Path(*path.parts[:2])
            if directory not in selected or ".." in path.parts:
                continue
            files = selected[directory]
            if path.name == "metadata.xml" or "files" in path.parts[2:]:
                files.append(path)
            if path in files:
                target = cache / path
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(archive.extractfile(entry).read())
    check_set(cache, [p for group in selected.values() for p in group], RECIPES)
    return selected


# Reviewed SRC_URI renames and additional files for the pinned release USE.
EXCEPTIONS = {
    "sci-mathematics/clipper2-1.5.4-r1": ["Clipper2_1.5.4.tar.gz"],
    "sci-mathematics/dataplot-20131220": ["dpsrc_2013_12_20.tar.gz", "dplib.2009_07_15.tar.gz"],
    "sci-mathematics/fricas-1.4.0": ["fricas-1.4.0-full.tar.bz2"],
    "sci-mathematics/nauty-2.8.8-r1": [
        "nauty2_8_8.tar.gz", "nauty_2.8.8+ds-1.debian.tar.xz", "nauty-includes.patch"
    ],
    "sci-mathematics/opensmt-2.9.2": ["opensmt-2.9.2.gh.tar.gz"],
    "sci-mathematics/twelf-1.7.1-r2": ["twelf-src-1.7.1.tar.gz"],
    "sci-mathematics/verit-2021.06.2": ["verit-2021.06.2-rmx.tar.gz"],
    "sci-ml/caffe2-2.12.0-r3": ["pytorch-2.12.0.tar.gz"],
    "sci-ml/safetensors-0.8.0": [
        "safetensors-0.8.0.gh.tar.gz", "safetensors-python-0.8.0-crates.tar.xz"
    ],
}


def resolve(cache, row, files, index):
    if lib.restricted(row, (cache / files[0]).read_text()):
        return {"status": "restricted", "reason": "release or ebuild RESTRICT"}
    if {"cuda", "rocm", "test"} & set(row["use"].split()):
        raise ValueError("unreviewed USE combination")
    manifest = (cache / files[1]).read_text().splitlines()
    items = []
    for name in lib.names_for(row["cpv"], EXCEPTIONS):
        fields, = [line.split() for line in manifest if line.startswith(f"DIST {name} ")]
        item = lib.archive(cache, name, index, fields)
        items.append(item)
        if item.get("restricted"):
            break
    return {"status": lib.status(items), "archives": items}


def stage(cache, out, row, files, result):
    cpv = row["cpv"]
    if result["status"] != "resolved":
        return dict(cpv=cpv, **result)
    dest = out / cpv
    hashes = {}
    for path in files:
        target = dest / "tree" / path
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(cache / path, target)
        hashes[str(path)] = lib.digest(target)
    dist = dest / "build/distfiles"
    dist.mkdir(parents=True)
    archives = []
    for item in result["archives"]:
        name = item["file"]
        shutil.copyfile(lib.cached(cache, item["url"], name), dist / name)
        sources.verify(dist / name, item["sha256"], item["size"], name)
        archives.append(dict(cpv=cpv, license=row["license"], **item))
    pq.write_table(pa.Table.from_pylist(archives, schema=sources.SOURCE_SCHEMA),
                   dest / "sources.parquet")
    ebuild = str(files[0])
    config = dict(cpv=cpv, use=row["use"], ebuild="gentoo/" + ebuild,
                  ebuild_sha256=hashes[ebuild], files=[a["file"] for a in archives])
    evidence = dict(cpv=cpv, revision=lib.TREE, files=hashes,
                    configurations=[config], archives=archives)
    (dest / "recipe.json").write_text(json.dumps(evidence, indent=2) + "\n")
    return dict(cpv=cpv, status="staged", configurations=1, archives=len(archives))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    args.out.mkdir(parents=True)
    packages, index = inputs(args.cache)
    groups = recipes(args.cache, packages)

    def recover(row):
        files = groups[Path(row["cp"])]
        result = resolve(args.cache, row, files, index)
        return stage(args.cache, args.out, row, files, result)

    with ThreadPoolExecutor(8) as pool:
        report = list(pool.map(recover, packages))
    (args.out / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    tables = [pq.read_table(args.out / r["cpv"] / "sources.parquet")
              for r in report if r["status"] == "staged"]
    combined = pa.concat_tables(tables) if tables else sources.SOURCE_SCHEMA.empty_table()
    pq.write_table(combined, args.out / "sources.parquet")
    print(f"staged={len(tables)} rows={len(combined)} unresolved={len(report) - len(tables)}")
    return int(len(tables) != len(report))


if __name__ == "__main__":
    raise SystemExit(main())
