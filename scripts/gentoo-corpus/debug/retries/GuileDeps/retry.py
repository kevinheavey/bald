"""Stage verified Guile inputs. Only --fetch accesses the network."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import tarfile

HERE = Path(__file__).resolve().parent
LOCK = json.loads((HERE / "inputs.json").read_text())
PACKAGES = LOCK["packages"]
RELEASE = "https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e/"
PILOT = RELEASE + "gentoo-debug/recovery-20261230/w001/part-01/"
SOURCE = "https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/resolve/d816a027f196fc4fa25e17e3fa50815deac0e394/"
SUMS = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"
GIT = "dev-scheme/guile-git-0.11.0"


def check(path, digest, algorithm="sha256"):
    with path.open("rb") as f:
        if hashlib.file_digest(f, algorithm).hexdigest() != digest:
            raise ValueError(f"{algorithm} mismatch for {path}")


def binary(cache, dep, online):
    path = cache / dep["sha256"]
    if online and not path.exists():
        start, length = dep["offset"], dep["stored_size"]
        compressed = path.with_suffix(".zst")
        subprocess.run(["curl", "-qfsSL", "--retry", "3", "--range",
                        f"{start}-{start+length-1}", "--max-filesize", str(length),
                        RELEASE + dep["pack"], "-o", compressed], check=True)
        if compressed.stat().st_size != length:
            raise ValueError(f"short range for {path}")
        tmp = path.with_suffix(".part")
        with tmp.open("wb") as f:
            subprocess.run(["zstd", "-dc", compressed], stdout=f, check=True)
        check(tmp, dep["sha256"])
        tmp.replace(path)
        compressed.unlink()
    check(path, dep["sha256"])
    check(path, dep["md5"], "md5")
    return path


def prepare(cache, out, targets):
    online = out is None
    cache.mkdir(parents=True, exist_ok=True)

    def obtain(name, url, digest):
        path = cache / name
        if online and not path.exists():
            tmp = path.with_suffix(".part")
            subprocess.run(["curl", "-qfsSL", "--retry", "3", url, "-o", tmp], check=True)
            check(tmp, digest)
            tmp.replace(path)
        check(path, digest)
        return path

    sums = obtain("SHA256SUMS", PILOT + "SHA256SUMS", SUMS)
    hashes = {name: h for h, name in map(str.split, sums.read_text().splitlines())}
    pins = json.loads(obtain("provenance.json", PILOT + "provenance.json",
                             hashes["provenance.json"]).read_text())
    tree = obtain("tree.tgz", "https://codeload.github.com/gentoo/gentoo/tar.gz/"
                  + pins["tree"], pins["tree_archive_sha256"])
    scripts = {}
    for name in ("configure.sh", "capture.sh", "compile.sh", "filter.py"):
        scripts[name] = obtain(name, PILOT + "build/" + name, hashes["build/" + name])
    for name, digest in pins["bald_scripts"].items():
        scripts[name] = HERE.parents[2] / name
        check(scripts[name], digest)

    archives = {}
    deps = {}
    for cpv in targets:
        recipe = PACKAGES[cpv]
        src = recipe["archive"]
        archives[cpv] = obtain(Path(src["file"]).name, SOURCE + src["file"], src["sha256"])
        for name in recipe["dependencies"]:
            if name not in deps:
                deps[name] = binary(cache, LOCK["objects"][name], online)
    if GIT in targets:
        extra = obtain("bytestructures-2.0.2.tar.gz",
                       "https://codeload.github.com/TaylanUB/scheme-bytestructures/tar.gz/v2.0.2",
                       "b0681daa006c80efd2fce5dc174ac439d44be8a9c2e70938e497efad08cd5659")
    if online:
        return
    check(cache / "base.tar", pins["base_tar_sha256"])
    out.mkdir()
    shutil.copy(scripts.pop("filter.py"), out)
    shared = ("profiles/", "eclass/", "licenses/", "metadata/layout.conf",
              "app-eselect/eselect-guile/", "dev-scheme/bytestructures/")
    dirs = tuple(re.split(r"-[0-9]", name, 1)[0] + "/" for name in [*targets, *deps])
    with tarfile.open(tree, "r|gz") as src:
        for member in src:
            member.name = member.name.partition("/")[2]
            if member.name.startswith(shared + dirs):
                src.extract(member, out / "tree", filter="data")
    for cpv in targets:
        recipe = PACKAGES[cpv]
        check(out / "tree" / recipe["ebuild"], recipe["ebuild_sha256"])
        seed = out / cpv.replace("/", "__")
        (seed / "distfiles").mkdir(parents=True)
        shutil.copy(archives[cpv], seed / "distfiles")
        if cpv == GIT:
            shutil.copy(extra, seed / "distfiles")
        for path in scripts.values():
            shutil.copy(path, seed)
        (seed / "packages").write_text(cpv + "\n")
        for name in recipe["dependencies"]:
            dest = seed / "binpkgs" / (name + ".gpkg.tar")
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(deps[name], dest)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("cpv", nargs="*")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--fetch", action="store_true")
    mode.add_argument("--stage", type=Path)
    args = parser.parse_args()
    targets = args.cpv or list(PACKAGES)
    if set(targets) - PACKAGES.keys() or len(set(targets)) != len(targets):
        parser.error("supply distinct exact Guile CPVs")
    prepare(args.cache, args.stage, targets)
