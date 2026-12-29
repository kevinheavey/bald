"""Fetch verified SoundDeps retry inputs or stage a fresh offline capture directory."""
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


SOURCES = "https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/resolve/d816a027f196fc4fa25e17e3fa50815deac0e394/"
MACRO = "boost-m4-0.4_p20250404.tar.gz"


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
    sums = obtain(cache / "pilot-sums", SHARD + "SHA256SUMS", SUMS, online)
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
        src = recipe["archive"]
        archives[cpv] = obtain(cache / Path(src["file"]).name, SOURCES + src["file"], src["sha256"], online)
        for name in recipe["dependencies"]:
            if name not in binaries:
                binaries[name] = binary(cache, LOCK["objects"][name], online)
    if "media-sound/ncmpcpp-0.10.1-r1" in targets:
        obtain(cache / MACRO, "https://codeload.github.com/tsuna/boost.m4/tar.gz/"
               "c88f9d1d27707d85ba39fbaeedddddd505e76e6c",
               "fe6dd2c78a76b776e62532aed69ab44f65050dacbd76b0ef1e83aeaea05b0b5d", online)
    if out is None:
        return
    check(cache / "base.tar", pins["base_tar_sha256"])
    out.mkdir()
    shutil.copyfile(scripts["filter.py"], out / "filter.py")
    # Keep the profile and eclasses but avoid copying the entire tree per CPV.
    files = {LOCK["packages"][c]["ebuild"].removeprefix("gentoo/"):
             LOCK["packages"][c]["ebuild_sha256"] for c in targets}
    shared = ("profiles/", "eclass/", "licenses/", "metadata/layout.conf", "dev-build/boost-m4/")
    shared += tuple(str(Path(f).parent) + "/" for f in files)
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
        recipe = dict(LOCK["packages"][cpv])
        if cpv == "media-sound/jack-audio-connection-kit-0.125.0-r1":
            patch = HERE / "jack-debug.patch"
            recipe["local_patch"] = {patch.name: hashlib.sha256(patch.read_bytes()).hexdigest()}
            shutil.copy(patch, seed)
        if cpv.startswith("media-sound/ncmpcpp-"):
            shutil.copy(cache / MACRO, seed)
            (seed / "package.use").write_text(recipe["package_use"])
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
        parser.error("supply distinct exact SoundDeps CPVs")
    prepare(args.cache, args.stage, targets, args.fetch)
