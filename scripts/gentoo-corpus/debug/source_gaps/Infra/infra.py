"""Recover local distfiles for the reviewed Infra release gap."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import re
import shutil
import sys
import tempfile

import pyarrow as pa
import pyarrow.parquet as pq

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import sources
from source_gaps.Haskell.resolve import INPUTS, recipes
from source_gaps.Libraries import resolve as lib
from source_gaps.OCaml.resolve import PINS, rows

PUBLIC = "74401795299e7be1654b8dd0f72a8b41ab0f639e"
PILOT = "gentoo-debug/recovery-20261230/w001/part-01"
CATEGORIES = ("app-containers", "app-metrics", "dev-db")
DEBUG = "9de2f28d03bc6fad8d2a2ad54c4013cba6dd984706148b10f4e165082c333a86"


def gap(invocations, debug, indexed):
    done = {r["cpv"] for r in debug if r["build_ok"] and r["cases"] > 0}
    exact = {r["cpv"] for r in indexed}
    missing = set()
    for category in CATEGORIES:
        release = {c for c in invocations if c.startswith(category + "/")}
        remaining = release - done
        print(category, len(release), "release", len(release & done), "debug",
              len(remaining & exact), "exact", len(remaining - exact), "missing")
        missing.update(remaining - exact)
    return missing


def inventory(cache):
    def public(name):
        return lib.download(f"{lib.HF}/resolve/{PUBLIC}/{name}", cache / name)

    listing = lib.download(
        f"https://huggingface.co/api/datasets/kheavey/gentoo-linker-corpus/revision/{PUBLIC}",
        cache / "listing",
    )
    paths = sorted(p for item in json.loads(listing.read_bytes())["siblings"]
                   if (p := item["rfilename"]).startswith("gentoo-debug/")
                   and p.endswith("/packages.parquet"))
    if len(paths) != 399 or any(".." in Path(p).parts for p in paths):
        raise ValueError("unexpected debug inventory")
    with ThreadPoolExecutor(8) as pool:
        files = list(pool.map(public, paths))
    sums = "".join(f"{name} {lib.digest(path)}\n" for name, path in zip(paths, files))
    if hashlib.sha256(sums.encode()).hexdigest() != DEBUG:
        raise ValueError("changed debug tables")
    if pq.read_schema(public(PILOT + "/sources.parquet")) != sources.SOURCE_SCHEMA:
        raise ValueError("unexpected pilot schema")
    for name, digest in PINS.items():
        path = (lib.download(sources.BASE + "sources.parquet", cache / "sources.parquet")
                if name.startswith("src/") else public(name))
        sources.verify(path, digest, None, name)
    indexed = rows(cache / "sources.parquet", "cpv file size sha256")
    debug = (r for path in files for r in rows(path, "cpv build_ok cases"))
    inv = pq.read_table(cache / "invocations.parquet", columns=["cpv"])
    missing = gap(inv["cpv"].unique().to_pylist(), debug, indexed)
    packages = [r for r in rows(cache / "packages.parquet", "cpv cp tree_commit use license restrict")
                if r["cpv"] in missing]
    if Counter(r["cpv"] for r in packages) != Counter(missing) or any(
        r["tree_commit"] != lib.TREE for r in packages
    ):
        raise ValueError("inconsistent release recipes")
    return packages, {Path(r["file"]).name: r for r in indexed}


def plan(row, recipe, manifest):
    if lib.restricted(row, recipe):
        raise sources.Restricted("release or recipe restricts fetch, mirror or bindist")
    # Reviewed non-live branches in the pinned snapshot. Most rename to P.tar.gz.
    pf = Path(row["cpv"]).name
    p = re.sub(r"-r\d+$", "", pf)
    pn = Path(row["cp"]).name
    pv = p.removeprefix(pn + "-")
    names = [p + ".tar.gz"]
    if pn in ("aardvark-dns", "netavark"):
        names = [p + ".crate", f"{pn}-v{pv}-vendor.tar.gz"]
    elif pn == "unbound-telemetry":
        crates, = re.findall(r'\bCRATES="([^"]+)"', recipe)
        names.extend(crate.replace("@", "-") + ".crate" for crate in crates.split())
        commit, = re.findall(r'RUST_NATIVE_TLS_COMMIT="([a-f0-9]{40})"', recipe)
        names.append(f"rust-native-tls-{commit}.crate")
    elif pn == "pglogical":
        names = ["REL" + pv.replace(".", "_") + ".tar.gz"]
    elif pn == "sqlite":
        major, minor, patch = map(int, pv.split("."))
        version = f"{major}{minor:02}{patch:02}00"
        names = [f"sqlite-src-{version}.zip"]
        if "doc" in row["use"].split():
            names.append(f"sqlite-doc-{version}.zip")
    elif pn == "valkey":
        names = [p + ".gh.tar.gz"]
    elif pn == "distrobuilder" and "verify-sig" in row["use"].split():
        names.append(p + ".tar.gz.asc")
    for suffix in ("-deps.tar.xz", "-vendor.tar.xz"):
        if "${P}" + suffix in recipe:
            names.append(p + suffix)
    result = []
    for name in names:
        fields, = [line.split() for line in manifest.splitlines() if line.startswith(f"DIST {name} ")]
        result.append(fields)
    return result


def stage(row, files, archives, cache, out):
    cpv = row["cpv"]
    prefix = row["cp"] + "/"
    recipe = prefix + Path(cpv).name + ".ebuild"
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        dest = Path(tmp) / "stage"
        hashes = {}
        for name, data in files.items():
            if name in (recipe, prefix + "Manifest", prefix + "metadata.xml") or name.startswith(prefix + "files/"):
                path = dest / "tree" / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(data)
                hashes[name] = lib.digest(path)
        dist = dest / "build/distfiles"
        dist.mkdir(parents=True)
        for item in archives:
            name = item["file"]
            shutil.copyfile(lib.cached(cache, item["url"], name), dist / name)
            sources.verify(dist / name, item["sha256"], item["size"], name)
        config = dict(cpv=cpv, use=row["use"], ebuild="gentoo/" + recipe,
                      ebuild_sha256=hashes[recipe], files=[a["file"] for a in archives])
        record = dict(cpv=cpv, revision=lib.TREE, configurations=[config], files=hashes, archives=archives)
        (dest / "recipe.json").write_text(json.dumps(record, indent=2) + "\n")
        pq.write_table(pa.Table.from_pylist(archives, schema=sources.SOURCE_SCHEMA), dest / "sources.parquet")
        (out / cpv).parent.mkdir(exist_ok=True)
        dest.rename(out / cpv)


def run(cache, out):
    out.mkdir(parents=True)
    packages, index = inventory(cache)
    url, digest = INPUTS["tree.tgz"]
    tree = lib.download(url, cache / "tree.tar.gz")
    sources.verify(tree, digest, None, "Gentoo snapshot")
    files = recipes(tree, packages)
    report, verified, pending = [], [], []
    with ThreadPoolExecutor(8) as pool:
        for row in packages:
            cpv = row["cpv"]
            prefix = row["cp"] + "/"
            try:
                jobs = plan(row, files[prefix + Path(cpv).name + ".ebuild"].decode(),
                            files[prefix + "Manifest"].decode())
            except sources.Restricted as exc:
                report.append(sources.failure(cpv, exc) | {"revision": lib.TREE})
                continue
            pending.append((row, [pool.submit(lib.archive, cache, f[1], index, f) for f in jobs]))
        for row, tasks in pending:
            cpv = row["cpv"]
            items = [task.result() for task in tasks]
            status = lib.status(items)
            if status == "resolved":
                archives = [dict(cpv=cpv, license=row["license"], **a) for a in items]
                stage(row, files, archives, cache, out)
                verified.extend(archives)
                status = "staged"
            count = sum("sha256" in item for item in items)
            report.append(dict(cpv=cpv, revision=lib.TREE, status=status, archives=count, results=items))
            print(status, cpv, flush=True)
    (out / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    pq.write_table(pa.Table.from_pylist(verified, schema=sources.SOURCE_SCHEMA), out / "sources.parquet")
    print(Counter(r["status"] for r in report), len(verified), "verified rows")
    return int(any(r["status"] != "staged" for r in report))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    raise SystemExit(run(args.cache, args.out))
