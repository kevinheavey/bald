"""Download pinned W33 GLib inputs anonymously or stage them strictly offline."""

import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile

HERE = Path(__file__).resolve().parent
DEBUG = HERE.parents[1]
sys.path.insert(0, str(DEBUG))
from retries.GlibDeps import stage as pilot
from retry_plan import SOURCES, TREE

SOURCE = f"https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/resolve/{SOURCES}/"
LOCK = json.loads((HERE / "inputs.json").read_bytes())
JOBS = LOCK["packages"]


def cp(cpv):
    return re.split(r"-[0-9]", cpv, 1)[0]


def distfile(cache, src, online):
    name = src["file"]
    url = name if name.startswith("https://distfiles.gentoo.org/") else SOURCE + name
    path = pilot.obtain(cache / Path(name).name, url, src["sha256"], online)
    if path.stat().st_size != src["size"]:
        raise ValueError(f"wrong size for {name}")
    return path


def prepare(cache, targets, out):
    if not targets or set(targets) - JOBS.keys() or len(set(targets)) != len(targets):
        raise ValueError("expected distinct exact W33Glib CPVs")
    online = out is None
    cache.mkdir(parents=True, exist_ok=True)

    def helper(name, digest):
        return pilot.obtain(cache / Path(name).name, pilot.PILOT + name, digest, online)

    sums = helper("SHA256SUMS", pilot.SUMS)
    hashes = {n: h for h, n in map(str.split, sums.read_text().splitlines())}
    pins = json.loads(helper("provenance.json", hashes["provenance.json"]).read_bytes())
    base = pilot.PINS["base"]
    if (pins["tree"], pins["sources"], pins["base_tar_sha256"]) != (TREE, SOURCES, base["sha256"]):
        raise ValueError("unexpected pilot inputs")
    pilot.unpack(cache / "base.tar", base, online)
    tree = pilot.obtain(cache / "tree.tgz", "https://codeload.github.com/gentoo/gentoo/tar.gz/" + TREE,
                        pins["tree_archive_sha256"], online)
    helper("build/filter.py", hashes["build/filter.py"])
    scripts = [helper("build/" + n, hashes["build/" + n]) for n in ("configure.sh", "compile.sh")]
    scripts.extend(pilot.check(DEBUG.parent / n, h) for n, h in pins["bald_scripts"].items())
    archives = {c: distfile(cache, JOBS[c]["archive"], online) for c in targets}
    accounts = [a for c in targets for a in JOBS[c].get("accounts", ())]
    binaries = {}
    for c in targets:
        for name in JOBS[c]["tools"]:
            if name not in archives:
                archives[name] = distfile(cache, LOCK["tools"][name], online)
        for name in JOBS[c]["binaries"]:
            if name not in binaries:
                obj = LOCK["binaries"][name]
                binaries[name] = pilot.unpack(cache / obj["sha256"], obj, online)
                if binaries[name].stat().st_size != obj["size"]:
                    raise ValueError(f"wrong binary size for {name}")
    if online:
        return

    out.mkdir()
    keep = ("profiles/", "licenses/", "eclass/", "metadata/layout.conf")
    keep += tuple(cp(c) + "/" for c in [*archives, *binaries, *accounts])
    with tarfile.open(tree, "r|gz") as src:
        for member in src:
            member.name = member.name.partition("/")[2]
            if member.name.startswith(keep):
                src.extract(member, out / "tree", filter="data")
    for c in targets:
        job = JOBS[c]
        ebuild = out / "tree" / cp(c) / (Path(c).name + ".ebuild")
        pilot.check(ebuild, job["ebuild_sha256"])
        seed = out / c.replace("/", "__")
        (seed / "distfiles").mkdir(parents=True)
        for path in dict.fromkeys(archives[n] for n in [c, *job["tools"]]):
            shutil.copyfile(path, seed / "distfiles" / path.name)
        for name in job["binaries"]:
            dest = seed / "binpkgs" / (name + ".gpkg.tar")
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(binaries[name], dest)
        for path in [*scripts, HERE / "guest.sh"]:
            shutil.copyfile(path, seed / path.name)
        # Record the target's compile-phase A even when Portage drops it later.
        subprocess.run([sys.executable, "-I", DEBUG / "capture_archives.py",
                        "--out", seed / "capture.sh"], check=True)
        (seed / "packages").write_text(c + "\n")
        for key in ("tools", "binaries", "accounts"):
            (seed / key).write_text("".join(n + "\n" for n in job.get(key, ())))
        digest = job["archive"]["sha256"]
        (seed / "target.sha256").write_text(f"{digest}  {archives[c].name}\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("targets", nargs="*")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--fetch", action="store_true")
    mode.add_argument("--stage", type=Path)
    args = parser.parse_args()
    prepare(args.cache, args.targets or list(JOBS), args.stage)
