"""Resolve public Qt inputs online, then independently verify and stage offline."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile

import pyarrow.parquet as pq

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
import sources
from retries.Audio.retry import check, download, obtain

ROOT = "https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/"
REV = "74401795299e7be1654b8dd0f72a8b41ab0f639e"
PILOT = "gentoo-debug/recovery-20261230/w001/part-01/"
SUMS = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"
RUNTIME = "96809a1c395dac2c02c58aac39bca353dc8ef572342279cde1a078d97454d2ff"
TARGETS = {"dev-vcs/svn2git-1.0.20": "svn-all-fast-export",
           "media-gfx/clockphoto-1.2-r1": "clockphoto"}


def binary(cache, dep, online):
    digest = dep["sha256"]
    path = cache / digest
    if online and not path.exists():
        start, size = dep["offset"], dep["stored_size"]
        with tempfile.TemporaryDirectory(dir=cache) as tmp:
            blob = Path(tmp) / "bin.zst"
            download(blob, ROOT + REV + "/" + dep["pack"], "--range",
                     f"{start}-{start + size - 1}", "--max-filesize", str(size))
            if blob.stat().st_size != size:
                raise ValueError("short binpkg range")
            raw = Path(tmp) / "bin"
            with raw.open("wb") as f:
                subprocess.run(["zstd", "-dc", blob], check=True, stdout=f)
            check(raw, digest)
            raw.rename(path)
    check(path, digest)
    check(path, dep["BINPKGMD5"], "md5")
    return path


def join(build, runtime, objects, pins):
    if (not build["build_ok"] or build["tree_commit"] != pins["tree"]
            or runtime["base_sha256"] != pins["base_tar_sha256"]
            or runtime["equal_use_substitutions"] or build["cpv"] != runtime["cpv"]):
        raise ValueError("wrong release configuration")
    installed = dict(json.loads(build["dependencies"]))
    deps = {}
    for item in runtime["dependencies"]:
        name = item["cpv"]
        meta = installed[name]
        if item["use"] != meta["USE"] or not meta["BINPKGMD5"] or name in deps:
            raise ValueError(f"unmatched provider {name}")
        deps[name] = dict(objects[item["sha256"]], **meta)
    return deps


def prepare(cache, out, targets, online):
    cache.mkdir(exist_ok=True, parents=True)
    url = ROOT + REV + "/"
    pilot = url + PILOT
    sums = obtain(cache / "SHA256SUMS", pilot + "SHA256SUMS", SUMS, online)
    hashes = {n: h for h, n in map(str.split, sums.read_text().splitlines())}

    def helper(name):
        return obtain(cache / Path(name).name, pilot + name, hashes[name], online)

    pins = json.loads(helper("provenance.json").read_bytes())
    if pins["sources"] != sources.REV:
        raise ValueError("wrong source revision")
    indexes = dict(pins["release_files"])
    indexes["runtime.parquet"] = RUNTIME

    def rows(name, key, values):
        file = name + ".parquet"
        path = obtain(cache / file, url + file, indexes[file], online)
        table = pq.read_table(path, filters=[(key, "in", list(values))])
        return {r[key]: r for r in table.to_pylist()}

    builds = rows("packages", "cpv", targets)
    runtime = rows("runtime", "cpv", targets)
    objects = rows("objects", "sha256", {d["sha256"] for row in runtime.values()
                                        for d in row["dependencies"]})
    plans = {c: join(builds[c], runtime[c], objects, pins) for c in targets}
    unique = {d["sha256"]: d for plan in plans.values() for d in plan.values()}
    with ThreadPoolExecutor(5) as pool:
        list(pool.map(lambda d: binary(cache, d, online), unique.values()))
    tree = obtain(cache / "tree.tgz", "https://codeload.github.com/gentoo/gentoo/tar.gz/"
                  + pins["tree"], pins["tree_archive_sha256"], online)
    scripts = [helper("build/" + n) for n in ("compile.sh", "capture.sh", "configure.sh")]
    shutil.copy(helper("build/filter.py"), out)
    for name, digest in pins["bald_scripts"].items():
        raw = f"https://raw.githubusercontent.com/kevinheavey/bald/{pins['bald']}/scripts/gentoo-corpus/"
        scripts.append(obtain(cache / name, raw + name, digest, online))
    release = sources.Release(cache, not online)
    dirs = {builds[c]["cp"] for c in targets}
    dirs.update(re.split(r"-[0-9]", n, 1)[0] for plan in plans.values() for n in plan)
    with tarfile.open(tree, "r|gz") as tar:
        for member in tar:
            member.name = member.name.partition("/")[2]
            if (member.name.startswith(("profiles/", "eclass/", "licenses/", "metadata/layout.conf"))
                    or member.name.rpartition("/")[0] in dirs):
                tar.extract(member, out / "tree", filter="data")
    for cpv, deps in plans.items():
        stage = out / "sources" / cpv
        build = builds[cpv]
        release.stage(cpv, build["use"], stage)
        recipe = json.loads((stage / "recipe.json").read_bytes())
        for name, digest in recipe["files"].items():
            path = out / "tree" / name
            if name.endswith("/Manifest"):
                lines = (stage / "tree" / name).read_bytes().splitlines(True)
                if path.read_bytes() != b"".join(s for s in lines if s.startswith(b"DIST ")):
                    raise ValueError("tree Manifest mismatch")
            else:
                check(path, digest)
        seed = out / cpv.replace("/", "__")
        shutil.copytree(stage / "build", seed)
        for script in scripts:
            shutil.copy(script, seed)
        for name, dep in deps.items():
            dest = seed / "binpkgs" / (name + ".gpkg.tar")
            dest.parent.mkdir(exist_ok=True, parents=True)
            shutil.copy(binary(cache, dep, False), dest)
        (seed / "packages").write_text(cpv + "\n")
        (seed / "package.use").write_text(build["package_use"])
        plan = dict(recipe=recipe, providers=deps, release=REV, pilot=PILOT,
                    tree=pins["tree"], base=pins["base_tar_sha256"], use=build["use"])
        (seed / "retry.json").write_text(json.dumps(plan, indent=2) + "\n")
    base = cache / "base.tar"
    if online and not base.exists():
        pack = "data/pack-00004.tar"
        archive = obtain(cache / "base.pack", url + pack, indexes[pack], True)
        part = cache / "base.partial"
        with tarfile.open(archive) as tar, part.open("wb") as f:
            with tar.extractfile(pins["base_tar_sha256"] + ".zst") as blob:
                with subprocess.Popen(["zstd", "-dc", "--long=27"], stdin=subprocess.PIPE,
                                      stdout=f) as proc:
                    shutil.copyfileobj(blob, proc.stdin)
                if proc.returncode:
                    raise ValueError("base decompression failed")
        check(part, pins["base_tar_sha256"])
        part.rename(base)
    check(base, pins["base_tar_sha256"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("cpv", nargs="*")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--fetch", action="store_true")
    mode.add_argument("--stage", type=Path)
    args = parser.parse_args()
    targets = args.cpv or list(TARGETS)
    if set(targets) - TARGETS.keys() or len(set(targets)) != len(targets):
        parser.error("expected distinct exact Qt CPVs")
    if args.fetch:
        with tempfile.TemporaryDirectory() as tmp:
            prepare(args.cache, Path(tmp), targets, True)
    else:
        args.stage.mkdir()
        prepare(args.cache, args.stage, targets, False)
