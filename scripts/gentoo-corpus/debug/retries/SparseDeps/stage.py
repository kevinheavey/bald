"""Stage the SparseDeps release into a trusted cache and fresh private seed."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys

import pyarrow.parquet as pq

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
import sources
from check_capture import require

ROOT = "https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e/"
PILOT = ROOT + "gentoo-debug/recovery-20261230/w001/part-01/build/"
TREE = "57dec8dc002a965c647f8d7acd4ffb459e7a31fc"
BASE = "856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843"
INDEX = {
    "objects.parquet": "0c82b5f1612d2baee71571449e0adca3f33c5931b1cc6d3ef267805f6fb9ee42",
    "packages.parquet": "5a1cf236ec31604aab5a8f4d89249a40b5620f6223e36fd30e1b3c2541c05c51",
    "runtime.parquet": "96809a1c395dac2c02c58aac39bca353dc8ef572342279cde1a078d97454d2ff",
}
BUILD = {
    "capture.sh": "d29b805ad21eea40e7f3c1336c2f95223a3a1e5c92b759075bb02efdf439fda3",
    "compile.sh": "17de6068b048797e8996bcba560f26866984bfd0513fe49a6577ee1b0e0c6d62",
    "configure.sh": "389ed4c2d5223bbc7ecd2a205ccd4aad78db23eb88008c315c3899ef4cbeab90",
    "filter.py": "b1dbc26c24ffd8f6348fe1bb7ec96617b81b3ed56944912fda7e050a1970d92f",
}
TARGETS = ["sci-libs/" + pf for pf in (
    "klu-1.3.9-r2", "coinor-csdp-6.2.0", "cholmod-3.0.14-r1", "spqr-2.0.9-r4", "umfpack-5.7.9-r1")]
# The release uses these providers in addition to the runtime overlays.
PROVIDERS = {"sci-libs/lapack-3.12.1-r2", "sci-libs/openblas-0.3.34", "sci-libs/flexiblas-3.5.0"}


def fetch(path, url, digest, offline, obj=None):
    if not path.exists():
        require(not offline, f"missing {path}")
        part = path.with_suffix(".partial")
        cmd = ["curl", "-qfsSL", "--retry", "3", "--proto", "=https"]
        if obj:
            start = obj["offset"]
            cmd += ["--range", f"{start}-{start + obj['stored_size'] - 1}"]
            packed = path.with_suffix(".zst")
            subprocess.run([*cmd, url, "-o", packed], check=True)
            require(packed.stat().st_size == obj["stored_size"], "bad range")
            subprocess.run(["zstd", "-df", packed, "-o", part], check=True)
            packed.unlink()
        else:
            subprocess.run([*cmd, url, "-o", part], check=True)
        sources.verify(part, digest, None, path.name)
        part.replace(path)
    sources.verify(path, digest, obj["size"] if obj else None, path.name)
    return path


def plan(cache):
    rows = pq.read_table(cache / "packages.parquet", filters=[("cpv", "in", TARGETS)])
    packages = {r["cpv"]: r for r in rows.to_pylist()}
    runtime = pq.read_table(cache / "runtime.parquet", filters=[("cpv", "in", TARGETS)])
    roots = {r["cpv"]: r for r in runtime.to_pylist()}
    overlays = {}
    result = {}
    for cpv in TARGETS:
        row = packages[cpv]
        require(row["tree_commit"] == TREE, "wrong tree")
        deps = {k: v for k, v in json.loads(row["dependencies"])
                if k.startswith("sci-libs/") and k != cpv}
        result[cpv] = dict(use=row["use"], dependencies=deps)
        if cpv in roots:
            root = roots[cpv]
            require(root["base_sha256"] == BASE, "wrong base")
            for dep in root["dependencies"]:
                name = dep["cpv"]
                require(dep["use"] == deps[name]["USE"], name)
                require(overlays.setdefault(name, dep["sha256"]) == dep["sha256"], name)
    for row in result.values():
        require(row["dependencies"].keys() <= overlays.keys() | PROVIDERS, "uncovered dependency")
    return result, overlays


def stage(cache, seed, offline):
    seed.mkdir()
    cache.mkdir(parents=True, exist_ok=True)
    for name, digest in INDEX.items():
        fetch(cache / name, ROOT + name, digest, offline)
    targets, overlays = plan(cache)
    objects = pq.read_table(cache / "objects.parquet",
                            filters=[("sha256", "in", [BASE, *overlays.values()])])
    objects = {r["sha256"]: r for r in objects.to_pylist()}
    bins = seed / "bin"
    bins.mkdir()
    for cpv, digest in overlays.items():
        obj = objects[digest]
        path = fetch(cache / digest, ROOT + obj["pack"], digest, offline, obj)
        shutil.copyfile(path, bins / (cpv.split("/")[1] + ".gpkg.tar"))
    release = sources.Release(cache, offline)
    dist = seed / "distfiles"
    dist.mkdir()
    for cpv, target in targets.items():
        config, = [r for r in release.configs[cpv] if r["use"] == target["use"]]
        target["archives"] = {}
        target["ebuild"] = config["ebuild"].removeprefix("gentoo/")
        target["ebuild_sha256"] = config["ebuild_sha256"]
        for name in config["files"]:
            row = release.sources[cpv, name]
            path = release.get(name, row["sha256"], row["size"])
            target["archives"][path.name] = row["sha256"]
            shutil.copyfile(path, dist / path.name)
    for name, digest in BUILD.items():
        shutil.copyfile(fetch(cache / name, PILOT + name, digest, offline), seed / name)
    for name, digest in {
        "collect.py": "ac1c5f2dad9465950607204cf31451ed28a09c71c94a3ec8ed239376d4ff7139",
        "ld-capture.py": "cfff45c7fbd6406a2979b41e3e7947a31aa6a59b5c5632da4a81710b60702f80",
    }.items():
        path = HERE.parents[2] / name
        sources.verify(path, digest, None, name)
        shutil.copyfile(path, seed / name)
    (seed / "packages").write_text("\n".join(TARGETS) + "\n")
    (seed / "plan.json").write_text(json.dumps(dict(targets=targets, overlays=overlays), indent=2))
    fetch(cache / "tree.tgz", "https://codeload.github.com/gentoo/gentoo/tar.gz/" + TREE,
          "a7a45c78c6961a6fd90fae0e8f034ba3a60c0baaafbdd5ddaf88cd9af6ab6ce0", offline)
    fetch(cache / "base.tar", ROOT + objects[BASE]["pack"], BASE, offline, objects[BASE])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("seed", type=Path)
    parser.add_argument("--offline", action="store_true")
    args = parser.parse_args()
    stage(args.cache, args.seed, args.offline)
