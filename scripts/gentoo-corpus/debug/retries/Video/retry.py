"""Fetch verified Video retry inputs or stage a fresh offline capture directory."""
import argparse
import hashlib
import json
import re
from pathlib import Path
import shutil
import subprocess
import tarfile

HERE = Path(__file__).resolve().parent
LOCK = json.loads((HERE / "inputs.json").read_text())
ROOT = "https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/"
RELEASE = ROOT + "74401795299e7be1654b8dd0f72a8b41ab0f639e/"
SHARD = RELEASE + "gentoo-debug/recovery-20261230/w001/part-01/"
SUMS = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"


def check(path, digest, algorithm="sha256"):
    with path.open("rb") as f:
        if hashlib.file_digest(f, algorithm).hexdigest() != digest:
            raise ValueError(f"{algorithm} mismatch for {path}")


def download(path, url, *args):
    subprocess.run(["curl", "-qfsSL", "--retry", "3", *args, url, "-o", path], check=True)


def obtain(path, url, digest, online):
    if online and not path.exists():
        tmp = path.with_suffix(".part")
        download(tmp, url)
        check(tmp, digest)
        tmp.replace(path)
    check(path, digest)
    return path


def binary(cache, dep, online):
    path = cache / dep["sha256"]
    if online and not path.exists():
        start, length = dep["offset"], dep["size"]
        compressed = path.with_suffix(".zst")
        download(compressed, RELEASE + dep["pack"], "--range", f"{start}-{start+length-1}",
                 "--max-filesize", str(length))
        if compressed.stat().st_size != length:
            raise ValueError(f"short range for {path}")
        tmp = path.with_suffix(".part")
        with tmp.open("wb") as f:
            subprocess.run(["zstd", "-dc", compressed], stdout=f, check=True)
        check(tmp, dep["sha256"])
        tmp.replace(path)
        compressed.unlink()
    check(path, dep["sha256"])
    check(path, dep["md5"], "md5")  # Cross-check packages.parquet BINPKGMD5.
    return path


def prepare(cache, out, targets, online):
    cache.mkdir(parents=True, exist_ok=True)
    sums = obtain(cache / "SHA256SUMS", SHARD + "SHA256SUMS", SUMS, online)
    hashes = {name: h for h, name in map(str.split, sums.read_text().splitlines())}
    pins = json.loads(obtain(cache / "provenance.json", SHARD + "provenance.json",
                             hashes["provenance.json"], online).read_text())
    tree = obtain(cache / "tree.tgz", "https://codeload.github.com/gentoo/gentoo/tar.gz/"
                  + pins["tree"], pins["tree_archive_sha256"], online)
    scripts = {}
    for name in ("configure.sh", "capture.sh", "compile.sh", "filter.py"):
        scripts[name] = obtain(cache / name, SHARD + "build/" + name, hashes["build/" + name], online)
    for name, h in pins["bald_scripts"].items():
        url = f"https://raw.githubusercontent.com/kevinheavey/bald/{pins['bald']}/scripts/gentoo-corpus/"
        scripts[name] = obtain(cache / name, url + name, h, online)
    archives, binaries = {}, {}
    for cpv in targets:
        recipe = LOCK["packages"][cpv]
        url = ROOT.replace("/resolve/", "-sources/resolve/") + pins["sources"]
        archives[cpv] = obtain(cache / recipe["file"], url + "/distfiles/" + recipe["source"],
                               recipe["sha256"], online)
        for name in recipe["dependencies"]:
            if name not in binaries:
                binaries[name] = binary(cache, LOCK["objects"][name], online)
    base = cache / "base.tar"
    if online and not base.exists():
        pack = "data/pack-00004.tar"
        path = obtain(cache / "base.pack", RELEASE + pack, pins["release_files"][pack], online)
        tmp = cache / "base.part"
        with tarfile.open(path) as archive, tmp.open("wb") as dest:
            with archive.extractfile(pins["base_tar_sha256"] + ".zst") as src:
                subprocess.run(["zstd", "-dc", "--long=27"], input=src.read(), stdout=dest, check=True)
        check(tmp, pins["base_tar_sha256"])
        tmp.replace(base)
    check(base, pins["base_tar_sha256"])
    if out is None:
        return
    out.mkdir()
    shutil.copyfile(scripts["filter.py"], out / "filter.py")
    # Keep the profile and eclasses but avoid copying the entire tree per CPV.
    files = {k: v for c in targets for k, v in LOCK["packages"][c]["files"].items()}
    shared = ("profiles/", "eclass/", "licenses/", "metadata/layout.conf")
    dep_dirs = tuple(re.split(r"-[0-9]", name, 1)[0] + "/" for name in binaries)
    with tarfile.open(tree, "r|gz") as src:
        for member in src:
            member.name = member.name.partition("/")[2]
            if member.name in files or member.name.startswith(shared + dep_dirs):
                src.extract(member, out / "tree", filter="data")
    for name, h in files.items():
        check(out / "tree" / name, h)
    for cpv in targets:
        seed = out / cpv.replace("/", "__")
        (seed / "distfiles").mkdir(parents=True)
        shutil.copy(archives[cpv], seed / "distfiles")
        for name, path in scripts.items():
            if name != "filter.py":
                shutil.copy(path, seed)
        (seed / "packages").write_text(cpv + "\n")
        recipe = LOCK["packages"][cpv]
        if cpv == "media-video/dvbsnoop-1.4.50-r3":
            # C23 turns old-style () callbacks into prototypes taking no arguments.
            helper = seed / "compile.sh"
            text = helper.read_text()
            needle = '"$flags" "$flags" "$flags" >> /etc/portage/make.conf'
            if text.count(needle) != 1:
                raise ValueError("unexpected pilot flag setup")
            helper.write_text(text.replace(needle, needle.replace(' "$flags" ', ' "$flags -std=gnu17" ')))
        deps = {name: LOCK["objects"][name] for name in recipe["dependencies"]}
        for name in deps:
            dest = seed / "binpkgs" / (name + ".gpkg.tar")
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(binaries[name], dest)
        (seed / "retry.json").write_text(json.dumps(dict(recipe, objects=deps), indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("cpv", nargs="*")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--fetch", action="store_true")
    mode.add_argument("--stage", type=Path)
    args = parser.parse_args()
    targets = args.cpv or list(LOCK["packages"])
    if set(targets) - LOCK["packages"].keys() or len(set(targets)) != len(targets):
        parser.error("supply distinct exact Video CPVs")
    prepare(args.cache, args.stage, targets, args.fetch)
