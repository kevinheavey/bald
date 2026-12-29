"""Fetch the public Emacs retry inputs or materialize a verified offline stage."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tarfile

HERE = Path(__file__).resolve().parent
LOCK = json.loads((HERE / "lock.json").read_text())
RELEASE = "https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e/"
PILOT = RELEASE + "gentoo-debug/recovery-20261230/w001/part-01/"
SUMS = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"


def check(path, digest, algorithm="sha256"):
    with path.open("rb") as stream:
        if hashlib.file_digest(stream, algorithm).hexdigest() != digest:
            raise ValueError(f"{algorithm} mismatch: {path}")


def obtain(path, digest, url, online, span=None):
    if online and not path.exists():
        tmp = path.with_name(path.name + ".part")
        cmd = ["curl", "-qfsSL", "--retry", "3", "--proto", "=https"]
        if span:
            start, size = span
            compressed = tmp.with_suffix(".zst")
            subprocess.run(cmd + ["--range", f"{start}-{start+size-1}",
                                  "--max-filesize", str(size), url, "-o", compressed], check=True)
            if compressed.stat().st_size != size:
                raise ValueError("short GPKG range")
            with tmp.open("wb") as f:
                subprocess.run(["zstd", "-dc", compressed], stdout=f, check=True)
            compressed.unlink()
        else:
            subprocess.run(cmd + [url, "-o", tmp], check=True)
        check(tmp, digest)
        tmp.replace(path)
    check(path, digest)
    return path


def prepare(cache, out):
    online = out is None
    cache.mkdir(parents=True, exist_ok=True)

    def get(name, digest, url, span=None):
        return obtain(cache / name, digest, url, online, span)

    sums = get("SHA256SUMS", SUMS, PILOT + "SHA256SUMS")
    hashes = {n: h for h, n in map(str.split, sums.read_text().splitlines())}
    pins = json.loads(get("provenance.json", hashes["provenance.json"],
                          PILOT + "provenance.json").read_text())
    tree = get("tree.tgz", pins["tree_archive_sha256"],
               "https://codeload.github.com/gentoo/gentoo/tar.gz/" + pins["tree"])
    scripts = []
    for name in ("filter.py", "configure.sh", "compile.sh", "capture.sh"):
        scripts.append(get(name, hashes["build/" + name], PILOT + "build/" + name))
    for name, digest in pins["bald_scripts"].items():
        scripts.append(get(name, digest, "https://raw.githubusercontent.com/kevinheavey/bald/"
                           + pins["bald"] + "/scripts/gentoo-corpus/" + name))
    sources = [get(name, *spec) for name, spec in LOCK["sources"].items()]
    binaries = {}
    for cpv, obj in LOCK["binary"].items():
        path = get(obj["sha256"], obj["sha256"], RELEASE + obj["pack"],
                   (obj["offset"], obj["stored_size"]))
        dep, = (t["extras"][cpv] for t in LOCK["targets"].values() if cpv in t["extras"])
        check(path, dep["BINPKGMD5"], "md5")
        binaries[cpv] = path

    base = cache / "base.tar"
    if online and not base.exists():
        pack = "data/pack-00004.tar"
        runtime = get("runtime.tar", pins["release_files"][pack], RELEASE + pack)
        tmp = cache / "base.part"
        with tarfile.open(runtime) as archive, tmp.open("wb") as f:
            member = archive.extractfile(pins["base_tar_sha256"] + ".zst")
            result = subprocess.Popen(["zstd", "-dc", "--long=27"], stdin=subprocess.PIPE, stdout=f)
            with result.stdin:
                shutil.copyfileobj(member, result.stdin)
            if result.wait():
                raise ValueError("runtime decompression failed")
        check(tmp, pins["base_tar_sha256"])
        tmp.replace(base)
    check(base, pins["base_tar_sha256"])
    if online:
        return
    out.mkdir()
    seed = out / "seed"
    (seed / "distfiles").mkdir(parents=True)
    for path in sources:
        shutil.copyfile(path, seed / "distfiles" / path.name)
    for path in scripts:
        shutil.copyfile(path, (out if path.name == "filter.py" else seed) / path.name)
    for cpv, path in binaries.items():
        dest = seed / "binpkgs" / (cpv + ".gpkg.tar")
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(path, dest)
    (seed / "packages").write_text("\n".join(LOCK["targets"]) + "\n")
    for name in ("bootstrap.sh", "target.sh"):
        shutil.copyfile(HERE / name, seed / name)
    prefixes = ("profiles/", "licenses/", "eclass/", "metadata/layout.conf",
                "app-editors/emacs/", "app-emacs/", "app-eselect/", "net-libs/liblockfile/",
                "dev-libs/utfcpp/", "media-libs/taglib/", "dev-libs/libvterm/")
    with tarfile.open(tree, "r|gz") as archive:
        for member in archive:
            member.name = member.name.partition("/")[2]
            if member.name.startswith(prefixes):
                archive.extract(member, out / "tree", filter="data")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--fetch", action="store_true")
    mode.add_argument("--stage", type=Path)
    args = parser.parse_args()
    prepare(args.cache, args.stage)
