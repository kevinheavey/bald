"""Fetch anonymous pinned inputs, or assemble offline seeds from a verified cache."""
import argparse
import hashlib
import json
import re
from pathlib import Path
import shutil
import subprocess
import tarfile

HERE = Path(__file__).resolve().parent
PINS = json.loads((HERE / "pins.json").read_text())
ROOT = "https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/"
RELEASE = ROOT + "74401795299e7be1654b8dd0f72a8b41ab0f639e/"
PILOT = RELEASE + "gentoo-debug/recovery-20261230/w001/part-01/"
SUMS = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"


def check(path, digest, algorithm="sha256"):
    with path.open("rb") as stream:
        if hashlib.file_digest(stream, algorithm).hexdigest() != digest:
            raise ValueError(f"{path}: wrong {algorithm}")
    return path


def download(url, path, *args):
    subprocess.run(["curl", "-qfsSL", "--proto", "=https", "--retry", "3",
                    *args, url, "-o", path], check=True)


def obtain(path, url, digest, online):
    if online and not path.exists():
        temp = path.with_name(path.name + ".part")
        download(url, temp)
        check(temp, digest).replace(path)
    return check(path, digest)


def unpack(path, obj, online):
    if online and not path.exists():
        start, size = obj["offset"], obj["stored_size"]
        blob = path.with_suffix(".zst")
        download(RELEASE + obj["pack"], blob, "--range", f"{start}-{start+size-1}",
                 "--max-filesize", str(size))
        if blob.stat().st_size != size:
            raise ValueError("short range")
        temp = path.with_suffix(".part")
        with temp.open("wb") as stream:
            subprocess.run(["zstd", "-dc", "--long=27", blob], stdout=stream, check=True)
        check(temp, obj["sha256"]).replace(path)
        blob.unlink()
    check(path, obj["sha256"])
    if "md5" in obj:
        check(path, obj["md5"], "md5")
    return path


def prepare(cache, targets, out):
    online = out is None
    cache.mkdir(parents=True, exist_ok=True)

    def pilot(name, digest):
        return obtain(cache / Path(name).name, PILOT + name, digest, online)

    sums = pilot("SHA256SUMS", SUMS)
    hashes = {n: h for h, n in map(str.split, sums.read_text().splitlines())}
    config = json.loads(pilot("provenance.json", hashes["provenance.json"]).read_text())
    scripts = [pilot("build/" + n, hashes["build/" + n])
               for n in ("capture.sh", "compile.sh", "configure.sh", "filter.py")]
    for name, digest in config["bald_scripts"].items():
        scripts.append(check(HERE.parents[2] / name, digest))
    tree = obtain(cache / "tree.tgz", "https://codeload.github.com/gentoo/gentoo/tar.gz/"
                  + config["tree"], config["tree_archive_sha256"], online)
    if PINS["base"]["sha256"] != config["base_tar_sha256"]:
        raise ValueError("base mismatch")
    unpack(cache / "base.tar", PINS["base"], online)
    binaries = {}
    for cpv in targets:
        job = PINS["packages"][cpv]
        src = job["archive"]
        obtain(cache / src["file"], src["url"], src["sha256"], online)
        for name in job["dependencies"]:
            obj = PINS["objects"][name]
            if name not in binaries:
                binaries[name] = unpack(cache / obj["sha256"], obj, online)
    if online:
        return
    out.mkdir()
    # Retain the pinned profile, eclasses and package directories needed by Portage.
    packages = tuple(re.split(r"-[0-9]", cpv, 1)[0] + "/" for cpv in [*targets, *binaries])
    keep = ("profiles/", "eclass/", "licenses/", "metadata/layout.conf") + packages
    with tarfile.open(tree, "r|gz") as src:
        for member in src:
            member.name = member.name.partition("/")[2]
            if member.name.startswith(keep):
                src.extract(member, out / "tree", filter="data")
    for cpv in targets:
        job = PINS["packages"][cpv]
        seed = out / cpv.replace("/", "__")
        (seed / "distfiles").mkdir(parents=True)
        (seed / "packages").write_text(cpv + "\n")
        if cpv == "app-text/wv2-0.4.2-r4":
            shutil.copyfile(HERE / "wv2-cmake4.patch", seed / "wv2-cmake4.patch")
        shutil.copy(cache / job["archive"]["file"], seed / "distfiles")
        for path in scripts:
            shutil.copyfile(path, seed / path.name)
        for name in job["dependencies"]:
            dest = seed / "binpkgs" / (name + ".gpkg.tar")
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(binaries[name], dest)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("targets", nargs="+", choices=PINS["packages"])
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--fetch", action="store_true")
    mode.add_argument("--stage", type=Path)
    args = parser.parse_args()
    prepare(args.cache, args.targets, args.stage)
