"""Fetch locked public files, or stage one fresh offline run."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tarfile

HERE = Path(__file__).resolve().parent
LOCK = json.loads((HERE / "inputs.json").read_text())
ROOT = "https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e/"
PILOT = ROOT + "gentoo-debug/recovery-20261230/w001/part-01/"
SOURCE = "https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/resolve/d816a027f196fc4fa25e17e3fa50815deac0e394/"
SUMS = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"
# Source-only build requirements absent from the runtime index. Portage also
# checks their BLAKE2B and SHA512 digests against the pinned tree Manifests.
EXTRA = {
    "dev-libs/libzia-4.75": (
        "x11-base/xorg-proto/",
        "https://www.x.org/releases/individual/proto/xorgproto-2025.1.tar.xz",
        "56898c716c0578df8a2d828c9c3e5c528277705c0484381a81960fe1a67668e8",
    ),
    "dev-lang/whitespace-0.4": (
        "app-text/dos2unix/",
        "https://waterlander.net/dos2unix/files/dos2unix-7.5.6.tar.gz",
        "63650acbd0c7fa8623429bcbf93a888e3351a1cad0f556cf41876f5673dd7d0b",
    ),
}


def check(path, digest, algorithm="sha256"):
    with path.open("rb") as f:
        if hashlib.file_digest(f, algorithm).hexdigest() != digest:
            raise ValueError(f"{algorithm} mismatch for {path}")


def obtain(cache, name, url, digest, online, dep=None):
    path = cache / name
    if online and not path.exists():
        part = cache / (name + ".part")
        args = ["curl", "-qfsSL", "--retry", "3", url]
        if dep:
            start, size = dep["offset"], dep["size"]
            blob = cache / (name + ".zst")
            subprocess.run(args + ["--range", f"{start}-{start+size-1}",
                                   "--max-filesize", str(size), "-o", blob], check=True)
            with part.open("wb") as f:
                subprocess.run(["zstd", "-dc", blob], stdout=f, check=True)
            blob.unlink()
        else:
            subprocess.run(args + ["-o", part], check=True)
        check(part, digest)
        part.replace(path)
    check(path, digest)
    if dep:
        check(path, dep["md5"], "md5")
    return path


def prepare(cache, targets, out):
    cache.mkdir(exist_ok=True, parents=True)

    def get(name, url, digest, dep=None):
        return obtain(cache, name, url, digest, out is None, dep)

    sums = get("SHA256SUMS", PILOT + "SHA256SUMS", SUMS)
    hashes = {name: h for h, name in map(str.split, sums.read_text().splitlines())}
    pins = json.loads(get("provenance.json", PILOT + "provenance.json",
                          hashes["provenance.json"]).read_text())
    tree = get("tree.tgz", "https://codeload.github.com/gentoo/gentoo/tar.gz/" + pins["tree"],
               pins["tree_archive_sha256"])
    scripts = [get(n, PILOT + "build/" + n, hashes["build/" + n])
               for n in ("capture.sh", "configure.sh", "compile.sh", "filter.py")]
    for n, digest in pins["bald_scripts"].items():
        url = f"https://raw.githubusercontent.com/kevinheavey/bald/{pins['bald']}/scripts/gentoo-corpus/{n}"
        scripts.append(get(n, url, digest))
    if out:
        check(cache / "base.tar", pins["base_tar_sha256"])
        out.mkdir()
        shutil.copy(cache / "filter.py", out)
    dirs = ["profiles/", "licenses/", "eclass/", "metadata/layout.conf"]
    for cpv in targets:
        recipe = LOCK[cpv]
        dirs.append(cpv.rsplit("-", 1)[0] + "/")
        archive = recipe["archive"]
        sources = [get(Path(archive["file"]).name, SOURCE + archive["file"], archive["sha256"])]
        if cpv in EXTRA:
            directory, url, digest = EXTRA[cpv]
            dirs.append(directory)
            sources.append(get(Path(url).name, url, digest))
        if out:
            seed = out / cpv.replace("/", "__")
            dist = seed / "distfiles"
            dist.mkdir(parents=True)
            for source in sources:
                shutil.copy(source, dist)
            for script in scripts:
                shutil.copy(script, seed)
            (seed / "packages").write_text(cpv + "\n")
        for name, dep in recipe["deps"].items():
            h = dep["sha256"]
            path = get(h, ROOT + dep["pack"], h, dep)
            if out:
                dest = seed / "binpkgs" / (name + ".gpkg.tar")
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy(path, dest)
                dirs.append(name.rsplit("-r", 1)[0].rsplit("-", 1)[0] + "/")
    if out:
        with tarfile.open(tree, "r|gz") as src:
            for member in src:
                member.name = member.name.partition("/")[2]
                if member.name.startswith(tuple(dirs)):
                    src.extract(member, out / "tree", filter="data")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("targets", nargs="*")
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--fetch", action="store_true")
    action.add_argument("--stage", type=Path)
    args = parser.parse_args()
    if set(args.targets) - LOCK.keys() or len(set(args.targets)) != len(args.targets):
        parser.error("expected distinct Toolchain CPVs")
    prepare(args.cache, args.targets or LOCK, args.stage)
