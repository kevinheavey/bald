"""Fetch public inputs or prepare a fresh offline W33LegacyC build directory."""

import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
DEBUG = HERE.parents[1]
sys.path.insert(0, str(DEBUG))
import retry_plan as release
from retries.GlibDeps.stage import PILOT, SUMS, check, obtain, unpack

PINS = json.loads((HERE / "inputs.json").read_bytes())
SOURCE = f"https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/resolve/{release.SOURCES}/"


def prepare(cache, targets, out):
    online = out is None
    cache.mkdir(parents=True, exist_ok=True)

    def pilot(name, digest):
        return obtain(cache / Path(name).name, PILOT + name, digest, online)

    sums = pilot("SHA256SUMS", SUMS)
    hashes = {name: h for h, name in map(str.split, sums.read_text().splitlines())}
    ref = json.loads(pilot("provenance.json", hashes["provenance.json"]).read_bytes())
    if (ref["tree"] != release.TREE or ref["sources"] != release.SOURCES
            or ref["base_tar_sha256"] != PINS["base"]["sha256"]):
        raise ValueError("unexpected pilot")
    scripts = [check(DEBUG.parent / name, digest) for name, digest in ref["bald_scripts"].items()]
    for name in ("configure.sh", "compile.sh", "capture.sh", "filter.py"):
        scripts.append(pilot("build/" + name, hashes["build/" + name]))
    tree = obtain(cache / "tree.tgz", "https://codeload.github.com/gentoo/gentoo/tar.gz/"
                  + ref["tree"], ref["tree_archive_sha256"], online)
    unpack(cache / "base.tar", PINS["base"], online)
    if out:
        out.mkdir()
        (out / "tree").mkdir()
        paths = ["profiles", "eclass", "licenses", "metadata/layout.conf"]
        for cpv in targets:
            job = PINS["targets"][cpv]
            paths.extend(job["files"])
            paths.extend(re.split(r"-[0-9]", dep, 1)[0] for dep in job["dependencies"])
        subprocess.run(["tar", "-xzf", tree, "--strip-components=1", "--no-same-owner",
                        "-C", out / "tree", *(f"gentoo-{release.TREE}/{p}" for p in paths)],
                       check=True)
    for cpv in targets:
        job = PINS["targets"][cpv]
        if out:
            for name, digest in job["files"].items():
                check(out / "tree" / name, digest)
            seed = out / cpv.replace("/", "__")
            (seed / "distfiles").mkdir(parents=True)
            (seed / "packages").write_text(cpv + "\n")
            for script in scripts:
                if script.name != "filter.py":
                    shutil.copyfile(script, seed / script.name)
        for name, digest in job["archives"].items():
            archive = obtain(cache / Path(name).name, SOURCE + name, digest, online)
            if out:
                shutil.copyfile(archive, seed / "distfiles" / archive.name)
        for name in job["dependencies"]:
            obj = PINS["binaries"][name]
            binary = unpack(cache / obj["sha256"], obj, online)
            if out:
                dest = seed / "binpkgs" / (name + ".gpkg.tar")
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(binary, dest)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("targets", nargs="*")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--fetch", action="store_true")
    mode.add_argument("--stage", type=Path)
    args = parser.parse_args()
    if set(args.targets) - PINS["targets"].keys() or len(set(args.targets)) != len(args.targets):
        parser.error("expected distinct exact W33LegacyC CPVs")
    prepare(args.cache, args.targets or PINS["targets"], args.stage)
