"""Derive compile eligibility first, then fetch or stage the W32 Go inputs."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile

import pyarrow.parquet as pq

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
import sources

URL = "https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e/"
PILOT = URL + "gentoo-debug/recovery-20261230/w001/part-01/"
GO = "7226736c2339719cda28fbf3a54d71aa63bcefe376e98cef00034268dab24840"
USE = "abi_x86_64 amd64 elibc_glibc kernel_linux"
CASES = {
    "app-editors/micro-2.0.15": "da840564a328924521f20d9c",
    "dev-db/rqlite-9.4.1": "50c55a8652b2bb471eae623a",
    "dev-util/git-bug-0.12.0": "e14f11b2b1d48020b7039061",
}


def shipped(row):
    return (row["origin"] == "full-build" and row["machine"] == "x86-64"
            and row["role"] == "shipped" and row["exit"] == 0
            and row["flavor"] in ("lld", "bfd") and row["output_kind"] in ("exec", "dyn"))


def select(packages, links):
    selected = {}
    for cpv, case in CASES.items():
        package, = [p for p in packages if p["cpv"] == cpv and p["build_ok"]]
        link, = [r for r in links if r["cpv"] == cpv and shipped(r)]
        dep = dict(json.loads(package["dependencies"]))["dev-lang/go-1.27.4"]
        if (link["case_id"] != case or package["use"] != USE
                or dep["BINPKGMD5"] != "6f2572dd49a44be847a4f3106f7aa70b"):
            raise ValueError(cpv)
        print(cpv, link["flavor"], link["ebuild_phase"], case, flush=True)
        if link["ebuild_phase"] == "compile":
            selected[cpv] = dict(link=link, go=dep, use=USE, ldflags=package["ldflags"])
    return selected


def prepare(cache, out):
    online = out is None

    def get(name, url, digest):
        path = cache / name
        if online and not path.exists():
            with tempfile.TemporaryDirectory(dir=cache) as tmp:
                part = Path(tmp) / "download"
                subprocess.run(["curl", "-qfsSL", "--retry", "3", url, "-o", part], check=True)
                sources.verify(part, digest, None, name)
                part.replace(path)
        sources.verify(path, digest, None, name)
        return path

    cache.mkdir(exist_ok=True, parents=True)
    sums = get("pilot.sums", PILOT + "SHA256SUMS",
               "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd")
    hashes = {n: h for h, n in map(str.split, sums.read_text().splitlines())}
    pins = json.loads(get("provenance.json", PILOT + "provenance.json",
                          hashes["provenance.json"]).read_text())
    if pins["sources"] != sources.REV:
        raise ValueError("sources revision")
    release = pins["release_files"]

    def rows(name, columns):
        path = get(name, URL + name, release[name])
        return pq.read_table(path, columns=columns.split(),
                             filters=[("cpv", "in", list(CASES))]).to_pylist()

    selected = select(rows("packages.parquet", "cpv build_ok use ldflags dependencies"),
                      rows("invocations.parquet", "cpv case_id origin machine role exit flavor "
                           "output_kind output ebuild_phase"))
    if not selected:
        raise ValueError("no compile targets")
    src = sources.Release(cache / "cache", not online)
    with tempfile.TemporaryDirectory(dir=cache) as tmp:
        for cpv in selected:
            dest = (Path(tmp) if online else out) / cpv.replace("/", "__")
            src.stage(cpv, USE, dest)
    go = get("go.tgz", "https://dl.google.com/go/go1.27.4.linux-amd64.tar.gz", GO)
    tree = get("tree.tgz", "https://codeload.github.com/gentoo/gentoo/tar.gz/" + pins["tree"],
               pins["tree_archive_sha256"])
    scripts = {}
    for name in ("filter.py", "configure.sh", "capture.sh", "compile.sh"):
        scripts[name] = get(name, PILOT + "build/" + name, hashes["build/" + name])
    for name, digest in pins["bald_scripts"].items():
        scripts[name] = HERE.parents[2] / name
        sources.verify(scripts[name], digest, None, name)
    base = cache / "base.tar"
    if online and not base.exists():
        pack = "data/pack-00004.tar"
        archive = get("base.pack", URL + pack, release[pack])
        with tarfile.open(archive) as tar, tempfile.TemporaryDirectory(dir=cache) as tmp:
            part = Path(tmp) / "base"
            with part.open("wb") as f:
                subprocess.run(["zstd", "-dc", "--long=27"],
                               input=tar.extractfile(pins["base_tar_sha256"] + ".zst").read(),
                               stdout=f, check=True)
            sources.verify(part, pins["base_tar_sha256"], None, "base")
            part.replace(base)
    sources.verify(base, pins["base_tar_sha256"], None, "base")
    if online:
        return
    shutil.copy(scripts.pop("filter.py"), out)
    shutil.copy(go, out)
    dirs = ("profiles/", "eclass/", "licenses/", "metadata/layout.conf", "dev-lang/go/")
    dirs += tuple(cpv.rsplit("-", 1)[0] + "/" for cpv in selected)
    with tarfile.open(tree, "r|gz") as tar:
        for item in tar:
            item.name = item.name.partition("/")[2]
            if item.name.startswith(dirs):
                tar.extract(item, out / "tree", filter="data")
    for cpv, info in selected.items():
        dest = out / cpv.replace("/", "__")
        recipe = json.loads((dest / "recipe.json").read_text())
        for name, digest in recipe["files"].items():
            if not name.endswith("/Manifest"):
                sources.verify(out / "tree" / name, digest, None, name)
        seed = dest / "build"
        for name, path in scripts.items():
            shutil.copy(path, seed / name)
        (seed / "packages").write_text(cpv + "\n")
        (dest / "release.json").write_text(json.dumps(dict(info, go_sha256=GO), indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--fetch", action="store_true")
    mode.add_argument("--stage", type=Path)
    args = parser.parse_args()
    if args.stage:
        args.stage.mkdir()
    prepare(args.cache, args.stage)
