"""Prepare verified inputs for the five offline terminal retries."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import re
import shutil
import sys
import tarfile
import tempfile

import pyarrow.parquet as pq

HERE = Path(__file__).resolve().parent
DEBUG = HERE.parents[1]
sys.path.insert(0, str(DEBUG))
import retry_plan as release
import sources
from retries.WindowDeps.retry import check, fetch

ROOT = f"https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/{release.REVISION}/"
PILOT = ROOT + release.PILOT + "/"
SUMS = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"
BINHOST = "https://distfiles.gentoo.org/releases/amd64/binpackages/23.0/x86-64/"
CYTHON = "dev-python/cython-3.3.1"
LXML = "dev-python/lxml-6.1.3"
CYTHON_URL = "https://distfiles.gentoo.org/distfiles/77/cython-3.3.1.tar.gz"
CYTHON_SHA = "e0e45989e821bef6aa9ae15c7d583ab5e055f7406c4b3624e49e06d24e90375a"
TOOLS = json.loads((HERE / "tools.json").read_bytes())
TARGETS = (
    "x11-terms/gnome-terminal-3.58.0",
    "x11-terms/mate-terminal-1.28.1",
    "x11-terms/sakura-3.8.9",
    "x11-terms/tilda-2.0.0",
    "x11-terms/xfce4-terminal-1.2.0-r1",
)


def providers(build, runtime):
    """Never choose a different build based only on CPV or USE (notably VTE)."""
    if (build["cpv"] != runtime["cpv"] or not build["build_ok"] or build["deps_exit"]
            or build["tree_commit"] != release.TREE or runtime["equal_use_substitutions"]
            or runtime["base_sha256"] != release.DIGESTS["base.tar"]):
        raise ValueError("wrong release build or substituted runtime")
    snapshot = json.loads(build["dependencies"])
    installed = dict(snapshot)
    if (len(installed) != len(snapshot) or installed[build["cpv"]]["USE"] != build["use"]
            or not runtime["outputs"]):
        raise ValueError("wrong installed snapshot or no shipped outputs")
    selected = {}
    for dep in runtime["dependencies"]:
        name = dep["cpv"]
        meta = installed[name]
        if name in selected or dep["use"] != meta["USE"] or not meta["BINPKGMD5"]:
            raise ValueError(f"wrong runtime variant for {name}")
        selected[name] = dict(meta, sha256=dep["sha256"])
    for name, (path, sha) in TOOLS.items():
        if name in installed:
            if name in selected or not installed[name]["BINPKGMD5"]:
                raise ValueError(f"ambiguous tool {name}")
            selected[name] = dict(installed[name], sha256=sha, path=path)
    return selected


def extract(tree, dest, directories):
    # Keep only the pinned profile, eclasses, licenses and selected packages.
    keep = ("profiles/", "licenses/", "eclass/", "metadata/layout.conf")
    with tarfile.open(tree, "r|gz") as archive:
        for item in archive:
            item.name = item.name.removeprefix(f"gentoo-{release.TREE}/")
            if item.name.startswith(keep) or "/".join(item.name.split("/")[:2]) in directories:
                archive.extract(item, dest, filter="data")


def stage_source(mirror, build, tree, stage):
    cpv = build["cpv"]
    mirror.stage(cpv, build["use"], stage)
    recipe = json.loads((stage / "recipe.json").read_bytes())
    for name, sha in recipe["files"].items():
        if name.endswith("/Manifest"):
            lines = (stage / "tree" / name).read_bytes().splitlines(keepends=True)
            if (tree / name).read_bytes() != b"".join(x for x in lines if x.startswith(b"DIST ")):
                raise ValueError("tree DIST mismatch")
        else:
            check(tree / name, sha)
    return recipe


def xml_tools(cache, out, mirror, online, build, seed):
    """Build itstool's Python dependency at the exact release CPV, slot and USE."""
    installed = dict(json.loads(build["dependencies"]))
    if LXML not in installed:
        return {}
    dist = seed / "distfiles"
    cython = fetch(cache / Path(CYTHON_URL).name, CYTHON_URL, CYTHON_SHA, online)
    manifest = (out / "tree/dev-python/cython/Manifest").read_text()
    prefix = f"DIST {cython.name} "
    entry, = [line.split() for line in manifest.splitlines() if line.startswith(prefix)]
    with cython.open("rb") as archive:
        sha512 = hashlib.file_digest(archive, "sha512").hexdigest()
    if int(entry[2]) != cython.stat().st_size or entry[entry.index("SHA512") + 1] != sha512:
        raise ValueError("Cython distfile differs from pinned tree")
    shutil.copyfile(cython, dist / cython.name)
    stage = out / "sources" / build["cpv"] / "xml"
    source = dict(cpv=LXML, use=installed[LXML]["USE"])
    recipe = stage_source(mirror, source, out / "tree", stage)
    archive, = recipe["archives"]
    shutil.copyfile(stage / "build/distfiles" / archive["file"], dist / archive["file"])
    return {
        CYTHON: dict(file=cython.name, sha256=CYTHON_SHA),
        LXML: dict(file=archive["file"], sha256=archive["sha256"]),
    }


def prepare(cache, out, targets, online):
    cache.mkdir(exist_ok=True, parents=True)
    sums = fetch(cache / "SHA256SUMS", PILOT + "SHA256SUMS", SUMS, online)
    hashes = {name: sha for sha, name in map(str.split, sums.read_text().splitlines())}

    def helper(name):
        return fetch(cache / Path(name).name, PILOT + name, hashes[name], online)

    ref = json.loads(helper("provenance.json").read_bytes())
    if (ref["tree"] != release.TREE or ref["sources"] != sources.REV
            or ref["base_tar_sha256"] != release.DIGESTS["base.tar"]):
        raise ValueError("unexpected pilot provenance")
    scripts = [helper("build/" + name) for name in ("capture.sh", "compile.sh", "configure.sh")]
    for name, sha in ref["bald_scripts"].items():
        scripts.append(check(DEBUG.parent / name, sha))
    shutil.copyfile(helper("build/filter.py"), out / "filter.py")
    tree = fetch(cache / "tree.tgz", "https://codeload.github.com/gentoo/gentoo/tar.gz/"
                 + ref["tree"], ref["tree_archive_sha256"], online)

    def rows(table, key, values):
        name = table + ".parquet"
        path = fetch(cache / name, ROOT + name, release.DIGESTS[name], online)
        data = pq.read_table(path, filters=[(key, "in", list(values))]).to_pylist()
        result = {r[key]: r for r in data}
        if len(data) != len(result) or result.keys() != set(values):
            raise ValueError(f"missing or duplicate {table} rows")
        return result

    builds = rows("packages", "cpv", targets)
    runtimes = rows("runtime", "cpv", targets)
    plans = {c: providers(builds[c], runtimes[c]) for c in targets}
    unique = {d["sha256"]: d for deps in plans.values() for d in deps.values()}
    objects = rows("objects", "sha256", {sha for sha, d in unique.items() if not d.get("path")}
                   | {ref["base_tar_sha256"]})

    def binary(sha):
        dep = unique[sha]
        dest = cache / (sha + ".gpkg")
        if dep.get("path"):
            fetch(dest, BINHOST + dep["path"], sha, online)
        else:
            obj = objects[sha]
            fetch(dest, ROOT + obj["pack"], sha, online, obj)
        check(dest, sha, dep["BINPKGMD5"])

    with ThreadPoolExecutor(4) as pool:
        list(pool.map(binary, unique))
    base = objects[ref["base_tar_sha256"]]
    fetch(cache / "base.tar", ROOT + base["pack"], base["sha256"], online, base)
    mirror = sources.Release(cache, offline=not online)
    dirs = {r["cp"] for r in builds.values()}
    dirs.update(re.split(r"-[0-9]", name, maxsplit=1)[0] for deps in plans.values() for name in deps)
    dirs.update(("dev-python/lxml", "dev-python/cython"))
    extract(tree, out / "tree", dirs)
    for cpv, deps in plans.items():
        seed = out / cpv.replace("/", "__")
        build = builds[cpv]
        recipe = stage_source(mirror, build, out / "tree", out / "sources" / cpv)
        shutil.copytree(out / "sources" / cpv / "build", seed)
        support = xml_tools(cache, out, mirror, online, build, seed)
        for source in scripts:
            shutil.copyfile(source, seed / source.name)
        for name, dep in deps.items():
            dest = seed / "binpkgs" / (name + ".gpkg.tar")
            dest.parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(check(cache / (dep["sha256"] + ".gpkg"), dep["sha256"],
                                  dep["BINPKGMD5"]), dest)
        (seed / "packages").write_text(cpv + "\n")
        (seed / "package.use").write_text(build["package_use"])
        plan = dict(cpv=cpv, recipe=recipe, use=build["use"], providers=deps,
                    license=build["license"], restrict=build["restrict"], ldflags=build["ldflags"],
                    source_tools=support, snapshot=dict(json.loads(build["dependencies"])),
                    shipped=[r["path"] for r in runtimes[cpv]["outputs"]],
                    release=release.REVISION, pilot=release.PILOT, provenance=ref)
        (seed / "retry.json").write_text(json.dumps(plan, indent=2) + "\n")
        print(cpv, len(deps), "verified binaries,", len(support), "source tools", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("targets", nargs="*")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--fetch", action="store_true")
    mode.add_argument("--stage", type=Path)
    mode.add_argument("--run", type=Path)
    parser.add_argument("--replay-from", type=Path, help="with --run, replay this prior run only")
    args = parser.parse_args()
    if args.replay_from and not args.run:
        parser.error("--replay-from requires --run with a new output directory")
    targets = args.targets or TARGETS
    if set(targets) - set(TARGETS) or len(set(targets)) != len(targets):
        parser.error("expected distinct exact terminal CPVs")
    if args.fetch:
        with tempfile.TemporaryDirectory() as tmp:
            prepare(args.cache, Path(tmp), targets, True)
    else:
        out = (args.stage or args.run).resolve()
        out.mkdir(mode=0o700)
        prepare(args.cache, out, targets, False)
        if args.run:
            from offline import run
            previous = args.replay_from.resolve() if args.replay_from else None
            run(args.cache.resolve(), out, targets, previous)


if __name__ == "__main__":
    main()
