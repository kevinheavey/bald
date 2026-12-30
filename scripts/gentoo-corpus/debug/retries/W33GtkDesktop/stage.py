"""Fetch pinned files, or generate fresh offline Docker inputs for W33."""
import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile

from recipe import LOCK, MIME, PROTO, TARGETS, binaries, support

HERE = Path(__file__).resolve().parent
DEBUG = HERE.parents[1]
sys.path.insert(0, str(DEBUG))
from check_capture import require
from retries.WindowDeps.retry import check, fetch

HUB = "https://huggingface.co/datasets/kheavey/gentoo-linker-corpus"
ROOT = f"{HUB}/resolve/{LOCK['revision']}/"
SRC = f"{HUB}-sources/resolve/{LOCK['sources']}/"
PILOT = ROOT + LOCK["pilot"] + "/"
SUMS = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"
# Build-only packages in packages.parquet, absent from runtime.parquet.
SUPPORT = {
    PROTO: ("https://xorg.freedesktop.org/archive/individual/proto/xorgproto-2025.1.tar.xz",
            "56898c716c0578df8a2d828c9c3e5c528277705c0484381a81960fe1a67668e8"),
    MIME: (SRC + "distfiles/2f/shared-mime-info-2.5.1.tar.bz2",
           "b75b420da9b0be9a3d99b1bee6ed87957b56ab54583ac1a97fbd0dc98ddddb25"),
    "dev-python/docutils-0.23": (
        "https://files.pythonhosted.org/packages/source/d/docutils/docutils-0.23.tar.gz",
        "746f5060322511280a1e50eb76846ed6bf2342984b2ac04dc42caa1a8d78799e"),
    "dev-util/gdbus-codegen-2.88.4": (
        SRC + "distfiles/7d/glib-2.88.4.tar.xz",
        "25fd169f3b2f91fe2391ad297883ce0fcf30c69fc789ffd1c9672d1332b1c5a8"),
}


def extract(tree, dest, cpvs):
    keep = ("profiles/", "eclass/", "licenses/", "metadata/layout.conf")
    keep += tuple(re.split(r"-[0-9]", name, 1)[0] + "/" for name in cpvs)
    with tarfile.open(tree, "r|gz") as archive:
        for entry in archive:
            entry.name = entry.name.removeprefix(f"gentoo-{LOCK['tree']}/")
            if entry.name.startswith(keep):
                archive.extract(entry, dest, filter="data")
    for cpv in cpvs & TARGETS.keys():
        job = TARGETS[cpv]
        check(dest / job["ebuild"], job["ebuild_sha256"])


def prepare(cache, targets, out):
    online = out is None
    cache.mkdir(parents=True, exist_ok=True)

    def pilot(name, digest):
        return fetch(cache / Path(name).name, PILOT + name, digest, online)

    sums = pilot("SHA256SUMS", SUMS)
    hashes = {p: h for h, p in map(str.split, sums.read_text().splitlines())}
    pins = json.loads(pilot("provenance.json", hashes["provenance.json"]).read_bytes())
    require(pins["tree"] == LOCK["tree"] and pins["sources"] == LOCK["sources"]
            and pins["base_tar_sha256"] == LOCK["base"]["sha256"], "pilot mismatch")
    pilot("build/filter.py", hashes["build/filter.py"])
    scripts = [pilot(f, hashes[f]) for f in ("build/configure.sh", "build/compile.sh")]
    for name, digest in pins["bald_scripts"].items():
        scripts.append(check(DEBUG.parent / name, digest))
    tree = fetch(cache / "tree.tgz", "https://codeload.github.com/gentoo/gentoo/tar.gz/" + LOCK["tree"],
                 pins["tree_archive_sha256"], online)

    def unpack(name, spec):
        return fetch(cache / name, ROOT + spec["pack"], spec["sha256"], online, spec)

    unpack("base.tar", LOCK["base"])
    cpvs = set(targets)
    files = {}
    for cpv in targets:
        job = TARGETS[cpv]
        paths = {"distfiles/" + Path(job["archive"]).name:
                 fetch(cache / Path(job["archive"]).name, SRC + job["archive"], job["sha256"], online)}
        for name in support(cpv):
            url, digest = SUPPORT[name]
            paths["distfiles/" + Path(url).name] = fetch(cache / Path(url).name, url, digest, online)
            cpvs.add(name)
        for name, spec in binaries(cpv).items():
            paths[f"binpkgs/{name}.gpkg.tar"] = unpack(spec["sha256"], spec)
            cpvs.add(name)
        files[cpv] = paths
    if online:
        return
    out.mkdir()
    extract(tree, out / "tree", cpvs)
    subprocess.run([sys.executable, "-I", DEBUG / "capture_archives.py", "--out", out / "capture.sh"],
                   check=True)
    for cpv, paths in files.items():
        seed = out / cpv.replace("/", "__")
        for name, src in paths.items():
            (seed / name).parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(src, seed / name)
        for src in [*scripts, out / "capture.sh", HERE / "guest.sh"]:
            shutil.copyfile(src, seed / src.name)
        (seed / "packages").write_text(cpv + "\n")
        (seed / "support").write_text("".join(f"={name}\n" for name in support(cpv)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("cpv", nargs="*")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--fetch", action="store_true")
    mode.add_argument("--stage", type=Path)
    args = parser.parse_args()
    if set(args.cpv) - TARGETS.keys() or len(args.cpv) != len(set(args.cpv)):
        parser.error("expected distinct, exact W33GtkDesktop CPVs")
    prepare(args.cache, args.cpv or TARGETS, args.stage)
