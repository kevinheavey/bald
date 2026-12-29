"""Stage verified sources for the pinned media-libs and media-gfx gap."""

import argparse
import hashlib
import json
import re
import shutil
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import pyarrow as pa
import pyarrow.parquet as pq

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import sources
from source_gaps.Haskell.resolve import INPUTS, recipes
from source_gaps.Libraries import resolve as lib

REV = "74401795299e7be1654b8dd0f72a8b41ab0f639e"
DEBUG_HASH = "07aa4ff58dd08588c931b8fa1bf76df902cc5d6e605f1ebf05c5c0923eaad463"
CATEGORIES = ("media-libs/", "media-gfx/")


def gap(release, debug, indexed):
    done = {r["cpv"] for r in debug if r["build_ok"] and r["bfd_exit"] == 0 and r["cases"] > 0}
    targets = set()
    for category in CATEGORIES:
        cpvs = {c for c in release if c.startswith(category)}
        remaining = cpvs - done
        missing = remaining - indexed
        print(category, "release", len(cpvs), "debug", len(cpvs & done),
              "exact", len(remaining & indexed), "gap", len(missing))
        targets.update(missing)
    return targets


def inputs(cache, pool):
    base = f"{lib.HF}/resolve/{REV}/"
    info = lib.download(f"https://huggingface.co/api/datasets/kheavey/gentoo-linker-corpus/revision/{REV}",
                        cache / "info")
    paths = sorted(x["rfilename"] for x in json.loads(info.read_text())["siblings"]
                   if re.fullmatch(r"gentoo-debug/(?:[\w-]+/)+packages\.parquet", x["rfilename"]))
    files = list(pool.map(lambda p: lib.download(base + p, cache / p), paths))
    sums = "".join(f"{p}:{lib.digest(f)}\n" for p, f in zip(paths, files))
    if hashlib.sha256(sums.encode()).hexdigest() != DEBUG_HASH:
        raise ValueError("incomplete or corrupt debug packages")

    def get(name, key, url=base):
        path = lib.download(url + name, cache / name)
        sources.verify(path, INPUTS[key][1], None, name)
        return path

    inv = get("invocations.parquet", "invocations.parquet")
    pkg = get("packages.parquet", "release.parquet")
    src = get("sources.parquet", "sources.parquet", sources.BASE)
    debug = pq.read_table(files, columns=["cpv", "build_ok", "bfd_exit", "cases"]).to_pylist()
    release = pq.read_table(inv, columns=["cpv"])["cpv"].unique().to_pylist()
    indexed = pq.read_table(src).to_pylist()
    wanted = gap(release, debug, {r["cpv"] for r in indexed})
    columns = ["cp", "cpv", "tree_commit", "license", "use", "restrict"]
    rows = [r for r in pq.read_table(pkg, columns=columns).to_pylist() if r["cpv"] in wanted]
    if len(rows) != len(wanted) or {r["cpv"] for r in rows} != wanted:
        raise ValueError("missing or ambiguous release metadata")
    url, digest = INPUTS["tree.tgz"]
    tree = lib.download(url, cache / "gentoo.tar.gz")
    sources.verify(tree, digest, None, tree.name)
    return rows, recipes(tree, rows), {Path(r["file"]).name: r for r in indexed}


# Reviewed SRC_URI forms for the pinned tree and release USE only.
def select(row, text, dist):
    p = re.sub(r"-r\d+$", "", Path(row["cpv"]).name)
    pn = Path(row["cp"]).name
    if set(row["use"].split()) & {"test", "verify-sig", "contrib", "contribdnn", "video_cards_nvk", "opencl"}:
        raise ValueError("unexpected conditional downloads")
    stem = p.replace("_rc", "-rc").replace("_p10", "-10")
    if pn in {"sdl2-image", "sdl2-mixer", "sdl2-ttf", "sdl3-image"}:
        stem = p.replace("sdl", "SDL").replace("-", "_", 1)
    stem = {
        "mesa-amber": p.replace("-amber", ""),
        "libmediainfo": p.replace("-", "_"),
        "virglrenderer": pn + "-" + p,
        "waffle": p.replace("-", "-v"),
        "pinta": p + ".gh",
    }.get(pn, stem)
    candidates = {stem + ".tar." + ext for ext in ("gz", "bz2", "xz")}
    (main,) = [name for name in dist if name in candidates]
    names = [main]
    names.extend({
        "fig2dev": ["fig2mpdf-1.1.2.tar.bz2"],
        "xfig": [p + "-modern-c.patch"],
        "libdovi": [p + "-vendor.tar.xz"],
        "opencv": ["ade-0.1.2e.tar.gz", p + "-fix_videowriter_raw_return_code.patch", p + "-eigen5.patch"],
        "tg_owt": ["libyuv-04821d1e7d60845525e8db55c7bcd41ef5be9406.tar.bz2"],
    }.get(pn, []))
    if pn in ("oxipng", "pinta"):
        key, sep, suffix = ("CRATES", "-", ".crate") if pn == "oxipng" else ("NUGETS", ".", ".nupkg")
        packages = re.search(rf'^{key}="([^"]+)"', text, re.M)[1].split()
        names.extend(item.replace("@", sep) + suffix for item in packages)
    if len(set(names)) != len(names) or not set(names) <= set(dist):
        raise ValueError(f"bad distfiles for {p}: {set(names) - set(dist)}")
    return names


def stage(row, files, shared, cache, out):
    cpv = row["cpv"]
    directory = row["cp"] + "/"
    recipe = directory + Path(cpv).name + ".ebuild"
    manifest = directory + "Manifest"
    text = files[recipe].decode()
    if row["tree_commit"] != lib.TREE:
        raise ValueError("wrong Gentoo tree")
    if lib.restricted(row, text):
        return dict(cpv=cpv, status="restricted", reason="release or recipe RESTRICT")
    lines = [line.split() for line in files[manifest].decode().splitlines() if line.startswith("DIST ")]
    names = select(row, text, [line[1] for line in lines])

    def fetch(name):
        if not name or Path(name).name != name or name == "..":
            raise ValueError("unsafe filename")
        (fields,) = [line for line in lines if line[1] == name]
        return lib.archive(cache, name, shared, fields)

    with ThreadPoolExecutor(4) as pool:
        archives = list(pool.map(fetch, names))
    status = lib.status(archives)
    if status != "resolved":
        return dict(cpv=cpv, status=status, archives=archives)

    dest = out / cpv
    dist = dest / "build/distfiles"
    dist.mkdir(parents=True)
    for item in archives:
        item.update(cpv=cpv, license=row["license"])
        path = lib.cached(cache, item["url"], item["file"])
        shutil.copyfile(path, dist / item["file"])
    hashes = {}
    for name, data in files.items():
        if name in (recipe, manifest, directory + "metadata.xml") or name.startswith(directory + "files/"):
            target = dest / "tree" / name
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
            hashes[name] = hashlib.sha256(data).hexdigest()
    config = dict(cpv=cpv, use=row["use"], ebuild="gentoo/" + recipe,
                  ebuild_sha256=hashes[recipe], base_recipe=False, files=names)
    record = dict(cpv=cpv, revision=lib.TREE, configurations=[config], files=hashes, archives=archives)
    (dest / "recipe.json").write_text(json.dumps(record, indent=2) + "\n")
    pq.write_table(pa.Table.from_pylist(archives, schema=sources.SOURCE_SCHEMA), dest / "sources.parquet")
    return dict(cpv=cpv, status="staged", archives=archives)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    with ThreadPoolExecutor(8) as pool:
        rows, files, shared = inputs(args.cache, pool)
        args.out.mkdir(parents=True)
        results = list(pool.map(lambda r: stage(r, files, shared, args.cache, args.out), rows))
    archives = [a for r in results if r["status"] == "staged" for a in r["archives"]]
    pq.write_table(pa.Table.from_pylist(archives, schema=sources.SOURCE_SCHEMA), args.out / "sources.parquet")
    (args.out / "report.json").write_text(json.dumps(results, indent=2) + "\n")
    print(Counter(r["status"] for r in results), len(archives), "rows")
    return int(any(r["status"] != "staged" for r in results))


if __name__ == "__main__":
    raise SystemExit(main())
