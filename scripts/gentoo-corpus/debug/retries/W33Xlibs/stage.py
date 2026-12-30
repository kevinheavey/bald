"""Fetch W33Xlibs inputs anonymously or stage a fresh run strictly from cache."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
DEBUG = HERE.parents[1]
sys.path.insert(0, str(DEBUG))
import retry_plan as release

LOCK = json.loads((HERE / "inputs.json").read_text())
HF = "https://huggingface.co/datasets/kheavey/gentoo-linker-corpus"
ROOT = f"{HF}/resolve/{release.REVISION}/"
SOURCES = f"{HF}-sources/resolve/{release.SOURCES}/"
PILOT = ROOT + release.PILOT + "/"
SUMS = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"
PROTO = "xorgproto-2025.1.tar.xz"
PROTO_SHA = "56898c716c0578df8a2d828c9c3e5c528277705c0484381a81960fe1a67668e8"

EXTRA_CFLAGS = {
    "media-libs/imlib-1.9.15-r9": "-g3",  # The snprintf fallback is empty on glibc.
    "media-sound/tk707-0.8-r2": "-std=gnu17",
    "x11-misc/kbdd-0.7.1": "-std=gnu17",
}


def check(path, digest, algorithm="sha256"):
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"missing or unsafe input: {path}")
    with path.open("rb") as stream:
        if hashlib.file_digest(stream, algorithm).hexdigest() != digest:
            raise ValueError(f"{algorithm} mismatch: {path}")
    return path


def obtain(path, url, digest, online, obj=None):
    if online and not path.exists():
        with tempfile.TemporaryDirectory(dir=path.parent) as tmp:
            result = Path(tmp) / "result"
            curl = ["curl", "-qfsSL", "--proto", "=https", "--retry", "3", url]
            if obj:
                start, size = obj["offset"], obj["stored_size"]
                blob = Path(tmp) / "object.zst"
                subprocess.run([*curl, "--range", f"{start}-{start+size-1}",
                                "--max-filesize", str(size), "-o", blob], check=True)
                if blob.stat().st_size != size:
                    raise ValueError(f"wrong range size: {path}")
                with result.open("wb") as stream:
                    subprocess.run(["zstd", "-dc", "--long=27", blob], stdout=stream, check=True)
            else:
                subprocess.run([*curl, "-o", result], check=True)
            check(result, digest).replace(path)
    else:
        check(path, digest)
    if obj and "md5" in obj:
        check(path, obj["md5"], "md5")
    return path


def stage_tree(archive, tree, targets, binaries):
    paths = ["profiles/", "licenses/", "eclass/", "metadata/layout.conf", "x11-base/xorg-proto/"]
    paths.extend(re.split(r"-[0-9]", c, maxsplit=1)[0] + "/" for c in [*targets, *binaries])
    prefixes = tuple(paths)
    with tarfile.open(archive, "r|gz") as src:
        for member in src:
            member.name = member.name.removeprefix("gentoo-" + release.TREE + "/")
            if member.name.startswith(prefixes):
                src.extract(member, tree, filter="data")
    check(tree / "x11-base/xorg-proto/xorg-proto-2025.1.ebuild",
          "7f72b797ef0b2e7992cea6924eada9dcacaea6e41cbbc83ac828957cf7fccef8")
    for cpv in targets:
        job = LOCK["packages"][cpv]
        check(tree / job["ebuild"], job["ebuild_sha256"])


def prepare(cache, targets, out, baseline=False):
    online = out is None
    if online:
        cache.mkdir(parents=True, exist_ok=True)

    def get(name, url, digest, obj=None):
        return obtain(cache / name, url, digest, online, obj)

    sums = get("SHA256SUMS", PILOT + "SHA256SUMS", SUMS)
    hashes = {name: digest for digest, name in map(str.split, sums.read_text().splitlines())}
    provenance = get("provenance.json", PILOT + "provenance.json", hashes["provenance.json"])
    ref = json.loads(provenance.read_bytes())
    base = LOCK["base"]
    if (ref["tree"] != release.TREE or ref["sources"] != release.SOURCES
            or ref["base_tar_sha256"] != base["sha256"]):
        raise ValueError("pilot provenance mismatch")
    scripts = [get(n, PILOT + "build/" + n, hashes["build/" + n])
               for n in ("capture.sh", "compile.sh", "configure.sh", "filter.py")]
    scripts.append(HERE / "guest.sh")
    scripts.extend(check(DEBUG.parent / name, h) for name, h in ref["bald_scripts"].items())
    tree = get("tree.tgz", "https://codeload.github.com/gentoo/gentoo/tar.gz/" +
               release.TREE, ref["tree_archive_sha256"])
    get("base.tar", ROOT + base["pack"], base["sha256"], base)
    proto = get(PROTO, "https://xorg.freedesktop.org/archive/individual/proto/" + PROTO, PROTO_SHA)
    binaries = {}
    for cpv in targets:
        job = LOCK["packages"][cpv]
        for path, digest in job["archives"].items():
            get(Path(path).name, SOURCES + path, digest)
        for name in job["dependencies"]:
            if name not in binaries:
                obj = LOCK["binaries"][name]
                sha = obj["sha256"]
                binaries[name] = get(sha, ROOT + obj["pack"], sha, obj)
    if online:
        return
    out.mkdir()
    stage_tree(tree, out / "tree", targets, binaries)
    for cpv in targets:
        job = LOCK["packages"][cpv]
        seed = out / cpv.replace("/", "__")
        dist = seed / "distfiles"
        dist.mkdir(parents=True)
        (seed / "packages").write_text(cpv + "\n")
        (seed / "package.use").write_text(job["package_use"])
        if not baseline and cpv in EXTRA_CFLAGS:
            (seed / "target.env").write_text('CFLAGS="${CFLAGS} ' + EXTRA_CFLAGS[cpv] + '"\n')
        shutil.copyfile(proto, dist / PROTO)
        for path in job["archives"]:
            name = Path(path).name
            shutil.copyfile(cache / name, dist / name)
        for name in job["dependencies"]:
            dest = seed / "binpkgs" / (name + ".gpkg.tar")
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(binaries[name], dest)
        for src in scripts:
            if src.name != "filter.py":
                shutil.copyfile(src, seed / src.name)
        if cpv == "app-editors/nedit-5.8":
            shutil.copyfile(HERE / "nedit-no-run.patch", seed / "nedit-no-run.patch")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("cache", type=Path)
    parser.add_argument("targets", nargs="*")
    parser.add_argument("--baseline", action="store_true", help="omit compiler workarounds")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--fetch", action="store_true")
    mode.add_argument("--stage", type=Path)
    args = parser.parse_args()
    if set(args.targets) - LOCK["packages"].keys() or len(args.targets) != len(set(args.targets)):
        parser.error("supply distinct exact W33Xlibs CPVs")
    prepare(args.cache, args.targets or list(LOCK["packages"]), args.stage, args.baseline)
