"""Prepare pinned Widget build inputs with anonymous HTTPS or a verified offline cache."""

import argparse
from concurrent.futures import ThreadPoolExecutor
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
import sources
from retries.GlibDeps import stage as pilot

MATE = "dev-libs/libmateweather-1.28.2"
TARGETS = (
    "dev-libs/gdl-3.40.0-r2",
    "dev-libs/granite-7.7.0",
    "dev-libs/libgnome-games-support-2.0.2",
    MATE,
    "dev-libs/libtimezonemap-0.4.6_p7",
)
RELEASE = "74401795299e7be1654b8dd0f72a8b41ab0f639e"
SHARD = "gentoo-debug/recovery-20261230/w001/part-01/"
SUMS = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"
BINHOST = "https://distfiles.gentoo.org/releases/amd64/binpackages/23.0/x86-64/"
# These build dependencies occur as runtime dependencies of other packages.
EXTRA = {"dev-libs/gobject-introspection-1.86.0-r1", "media-libs/libglvnd-1.7.0",
         "dev-libs/libsass-3.6.6"}
CYTHON = "dev-python/cython-3.3.1"
LXML = "dev-python/lxml-6.1.3"
CYTHON_TAR = "cython-3.3.1.tar.gz"
CYTHON_HASH = "e0e45989e821bef6aa9ae15c7d583ab5e055f7406c4b3624e49e06d24e90375a"


def sums(path):
    return {name: digest for digest, name in (line.split("  ", 1) for line in path.read_text().splitlines())}


def binhost():
    result = {}
    for path, digest in sums(HERE / "binhost.sha256").items():
        category, package, leaf = path.split("/")
        match = re.fullmatch(r"(.+)-[0-9]+\.gpkg\.tar", leaf)
        if not match or not match[1].startswith(package + "-"):
            raise ValueError(f"invalid binhost pin {path}")
        name = f"{category}/{match[1]}"
        if name in result or not re.fullmatch(r"[a-f0-9]{64}", digest):
            raise ValueError(f"invalid binhost digest or duplicate for {name}")
        result[name] = dict(path=path, sha256=digest)
    return result


def bootstrap(cache, online):
    if pilot.RELEASE != pilot.ROOT + RELEASE + "/" or pilot.PILOT != pilot.RELEASE + SHARD:
        raise ValueError("wrong pilot")
    get = pilot.obtain
    hashes = sums(get(cache / "SHA256SUMS", pilot.PILOT + "SHA256SUMS", SUMS, online))
    provenance = get(cache / "provenance.json", pilot.PILOT + "provenance.json",
                     hashes["provenance.json"], online)
    pins = json.loads(provenance.read_text())
    if pins["sources"] != sources.REV or pins["release_files"]["src/SHA256SUMS"] != sources.SUMS:
        raise ValueError("wrong source revision")
    release = sums(get(cache / "release.sums", pilot.RELEASE + "SHA256SUMS",
                       pins["release_files"]["SHA256SUMS"], online))
    for name in ("packages.parquet", "runtime.parquet", "objects.parquet"):
        get(cache / name, pilot.RELEASE + name, release[name], online)
    for name in ("configure.sh", "capture.sh", "compile.sh", "filter.py"):
        get(cache / name, pilot.PILOT + "build/" + name, hashes["build/" + name], online)
    for name, digest in pins["bald_scripts"].items():
        pilot.check(DEBUG.parent / name, digest)
    get(cache / "tree.tgz", "https://codeload.github.com/gentoo/gentoo/tar.gz/" + pins["tree"],
        pins["tree_archive_sha256"], online)
    return pins


def records(cache, targets, pins):
    def table(name, **kw):
        return pq.read_table(cache / f"{name}.parquet", **kw)

    query = [("cpv", "in", list(targets))]
    packages = table("packages", filters=query).to_pylist()
    runs = table("runtime", filters=query).to_pylist()
    runtime = {r["cpv"]: r for r in runs}
    if len(runs) != len(targets) or set(runtime) != set(targets):
        raise ValueError("expected one runtime row per exact CPV")
    extra = table("runtime", columns=["dependencies"])
    variants = set()
    for batch in extra.to_batches(max_chunksize=256):
        for row in batch.to_pylist():
            for dep in row["dependencies"]:
                if dep["cpv"] in EXTRA:
                    variants.add((dep["cpv"], dep["use"], dep["sha256"]))

    jobs, host = {}, binhost()
    for pkg in packages:
        cpv = pkg["cpv"]
        run = runtime[cpv]
        if (not pkg["build_ok"] or pkg["tree_commit"] != pins["tree"]
                or run["base_sha256"] != pins["base_tar_sha256"] or run["equal_use_substitutions"]):
            raise ValueError(f"unexpected release row for {cpv}")
        deps = dict(json.loads(pkg["dependencies"]))
        binaries = {d["cpv"]: d["sha256"] for d in run["dependencies"]}
        for dep in run["dependencies"]:
            if dep["use"] != deps[dep["cpv"]]["USE"]:
                raise ValueError(f"runtime USE mismatch for {dep['cpv']}")
        for name in EXTRA & deps.keys():
            digest, = {h for n, use, h in variants if n == name and use == deps[name]["USE"]}
            binaries[name] = digest
        if binaries.keys() & host.keys():
            raise ValueError(f"overlapping binary sources for {cpv}")
        for name in host.keys() & deps.keys():
            binaries[name] = host[name]["sha256"]
        output, = run["outputs"]
        jobs[cpv] = dict(cpv=cpv, use=pkg["use"], ldflags=pkg["ldflags"],
                         package_use=pkg["package_use"], library=Path(output["path"]).name,
                         dependencies=deps, binaries=binaries)
    if set(jobs) != set(targets) or len(packages) != len(targets):
        raise ValueError("missing release package")
    digests = {pins["base_tar_sha256"]}
    for job in jobs.values():
        digests.update(h for n, h in job["binaries"].items() if n not in host)
    objects = {o["sha256"]: o for o in table("objects", filters=[
        ("sha256", "in", sorted(digests))]).to_pylist()}
    if objects.keys() != digests:
        raise ValueError("missing object")
    return jobs, objects


def cache_binaries(cache, jobs, objects, online):
    host = binhost()
    binaries = {}
    for job in jobs.values():
        for name, digest in job["binaries"].items():
            md5 = job["dependencies"][name]["BINPKGMD5"]
            if not md5 or binaries.setdefault(name, (digest, md5)) != (digest, md5):
                raise ValueError(f"inconsistent variant of {name}")

    def obtain(name):
        digest, md5 = binaries[name]
        if name in host:
            path = host[name]["path"]
            dest = cache / "gentoo" / path
            if online:
                dest.parent.mkdir(parents=True, exist_ok=True)
            pilot.obtain(dest, BINHOST + path, digest, online)
            return name, pilot.check(dest, md5, "md5")
        return name, pilot.unpack(cache / digest, objects[digest] | {"md5": md5}, online)

    with ThreadPoolExecutor(4) as pool:
        return dict(pool.map(obtain, sorted(binaries)))


def extract_tree(cache, out, names):
    keep = ("profiles/", "eclass/", "licenses/", "metadata/layout.conf") + tuple(
        re.split(r"-[0-9]", n, maxsplit=1)[0] + "/" for n in sorted(names))
    with tarfile.open(cache / "tree.tgz", "r|gz") as src:
        for member in src:
            member.name = member.name.partition("/")[2]
            if member.name.startswith(keep):
                src.extract(member, out / "tree", filter="data")


def stage_recipe(source, cpv, use, seed, tree):
    source.stage(cpv, use, seed)
    recipe = json.loads((seed / "recipe.json").read_text())
    for name, digest in recipe["files"].items():
        # The source index has expanded Manifests. Use the tree's thin DIST lines.
        if not name.endswith("/Manifest"):
            pilot.check(tree / name, digest)
        else:
            thin = (tree / name).read_text().splitlines()
            expanded = (seed / "tree" / name).read_text().splitlines()
            for archive in recipe["archives"]:
                line, = [s for s in expanded if s.startswith("DIST " + archive["file"] + " ")]
                if line not in thin:
                    raise ValueError(f"wrong Manifest for {archive['file']}")
    return {a["file"]: a["sha256"] for a in recipe["archives"]}


def seed_job(cache, out, job, binaries, source):
    cpv = job["cpv"]
    seed = out / cpv.replace("/", "__")
    tree = out / "tree"
    job["archives"] = stage_recipe(source, cpv, job["use"], seed, tree)
    (seed / "build/distfiles").rename(seed / "distfiles")
    if cpv == MATE:
        # itstool needs lxml. Rebuild the release versions and USE from source.
        stage_recipe(source, LXML, job["dependencies"][LXML]["USE"], seed / "lxml", tree)
        manifest = (tree / "dev-python/cython/Manifest").read_text().splitlines()
        dist, = [s.split() for s in manifest if s.startswith(f"DIST {CYTHON_TAR} ")]
        pilot.check(cache / CYTHON_TAR, dist[dist.index("SHA512") + 1], "sha512")
        shutil.copytree(seed / "lxml/build/distfiles", seed / "distfiles", dirs_exist_ok=True)
        shutil.copyfile(cache / CYTHON_TAR, seed / "distfiles" / CYTHON_TAR)
    for name in job["binaries"]:
        dest = seed / "binpkgs" / (name + ".gpkg.tar")
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(binaries[name], dest)
    for name in ("configure.sh", "compile.sh", "capture.sh"):
        shutil.copyfile(cache / name, seed / name)
    for name in ("collect.py", "ld-capture.py"):
        shutil.copyfile(DEBUG.parent / name, seed / name)
    (seed / "packages").write_text(cpv + "\n")
    (seed / "package.use").write_text(job["package_use"])
    (seed / "plan.json").write_text(json.dumps(job, indent=2, sort_keys=True) + "\n")


def prepare(cache, targets, out=None):
    if not targets or not set(targets) <= set(TARGETS) or len(set(targets)) != len(targets):
        raise ValueError("expected distinct exact W35Widgets CPVs")
    online = out is None
    if online:
        cache.mkdir(parents=True, exist_ok=True)
    pins = bootstrap(cache, online)
    jobs, objects = records(cache, targets, pins)
    pilot.unpack(cache / "base.tar", objects[pins["base_tar_sha256"]], online)
    binaries = cache_binaries(cache, jobs, objects, online)
    source = sources.Release(cache, offline=not online)
    if MATE in targets:
        pilot.obtain(cache / CYTHON_TAR, "https://distfiles.gentoo.org/distfiles/77/" + CYTHON_TAR,
                     CYTHON_HASH, online)
    if online:
        with tempfile.TemporaryDirectory(dir=cache) as tmp:
            for cpv, job in jobs.items():
                source.stage(cpv, job["use"], Path(tmp) / cpv)
                if cpv == MATE:
                    source.stage(LXML, job["dependencies"][LXML]["USE"], Path(tmp) / LXML)
    else:
        out.mkdir()
        tools = {CYTHON, LXML} if MATE in targets else set()
        extract_tree(cache, out, set(targets) | binaries.keys() | tools)
        for job in jobs.values():
            seed_job(cache, out, job, binaries, source)
    print(f"Verified {len(jobs)} target(s) and {len(binaries)} binary dependencies")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("targets", nargs="*")
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--fetch", action="store_true")
    action.add_argument("--stage", type=Path)
    args = parser.parse_args()
    prepare(args.cache, args.targets or TARGETS, args.stage)
