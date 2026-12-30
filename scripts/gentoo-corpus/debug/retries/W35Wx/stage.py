"""Stage only the five wxWidgets debug retries from a verified private cache."""

import argparse
from collections import defaultdict
import json
from pathlib import Path
import re
import shutil
import sys
import tarfile
import tempfile

import pyarrow as pa
import pyarrow.compute as pc
import pyarrow.parquet as pq

HERE = Path(__file__).resolve().parent
DEBUG = HERE.parents[1]
sys.path.insert(0, str(DEBUG))
import check_capture
import retry_plan as release
import sources
from retries.GlibDeps import stage as fetch

TARGETS = {
    "app-editors/wxhexeditor-0.24-r4": ["wxHexEditor"],
    "app-text/diff-pdf-0.5.1-r1": ["diff-pdf"],
    "app-text/xchm-1.37-r1": ["xchm"],
    "games-board/openyahtzee-1.9.3-r3": ["openyahtzee"],
    "games-misc/sound-of-sorting-0.6.6_pre20221012-r1": ["sound-of-sorting", "sorting-test"],
}
# Additional build dependencies available as dependency objects of other jobs.
EXTRA = {"dev-libs/gobject-introspection-1.86.0-r1", "media-libs/libglvnd-1.7.0"}
BUILD_ONLY = {
    "games-board/openyahtzee-1.9.3-r3": {"dev-libs/boost-1.91.0-r3"},
    "games-misc/sound-of-sorting-0.6.6_pre20221012-r1": {"media-libs/libsdl-1.2.68"},
}
BINHOST = "https://distfiles.gentoo.org/releases/amd64/binpackages/23.0/x86-64/"


def support():
    result = {}
    for line in (HERE / "binhost.sha256").read_text().splitlines():
        digest, path = line.split()
        category, _, filename = path.split("/")
        cpv = category + "/" + filename.rsplit("-", 1)[0]
        result[cpv] = dict(sha256=digest, url=BINHOST + path)
    return result


def pilot(cache, online):
    if (fetch.PILOT != fetch.ROOT + release.REVISION + "/" + release.PILOT + "/"
            or sources.REV != release.SOURCES):
        raise ValueError("mismatched release helpers")

    def get(name, digest):
        return fetch.obtain(cache / Path(name).name, fetch.PILOT + name, digest, online)

    sums = get("SHA256SUMS", fetch.SUMS)
    hashes = {n: h for h, n in map(str.split, sums.read_text().splitlines())}
    pins = json.loads(get("provenance.json", hashes["provenance.json"]).read_text())
    if (pins["tree"] != release.TREE or pins["sources"] != sources.REV
            or pins["configuration"] != "debug" or pins["linker_sha256"] != check_capture.LINKER
            or pins["base_tar_sha256"] != release.DIGESTS["base.tar"]):
        raise ValueError("pilot provenance mismatch")
    scripts = [get("build/" + n, hashes["build/" + n])
               for n in ("configure.sh", "capture.sh", "compile.sh", "filter.py")]
    for name, digest in pins["bald_scripts"].items():
        scripts.append(fetch.check(DEBUG.parent / name, digest))
    fetch.obtain(cache / "tree.tgz", "https://codeload.github.com/gentoo/gentoo/tar.gz/"
                 + release.TREE, pins["tree_archive_sha256"], online)
    return scripts


def select(package, runtime, variants, base):
    cpv = package["cpv"]
    rows = json.loads(package["dependencies"])
    snapshot = dict(rows)
    if (not package["build_ok"] or package["tree_commit"] != release.TREE
            or package["deps_exit"] or package["restrict"] or not package["license"]
            or len(snapshot) != len(rows) or cpv not in snapshot or snapshot[cpv]["USE"] != package["use"]
            or runtime["cpv"] != cpv or runtime["equal_use_substitutions"]
            or [o["path"] for o in runtime["outputs"]] != ["/usr/bin/" + TARGETS[cpv][0]]):
        raise ValueError(f"unexpected release job for {cpv}")
    if not base <= {release.identity(k, v) for k, v in snapshot.items()}:
        raise ValueError(f"base differs for {cpv}")
    binaries = support()
    for dep in runtime["dependencies"]:
        name = dep["cpv"]
        if name in binaries or dep["use"] != snapshot[name]["USE"]:
            raise ValueError(f"runtime variant mismatch for {name}")
        binaries[name] = dict(sha256=dep["sha256"])
    for name in sorted(EXTRA | BUILD_ONLY.get(cpv, set())):
        digest, = variants[name, snapshot[name]["USE"]]
        binaries[name] = dict(sha256=digest)
    if cpv in binaries or any(not snapshot[n]["BINPKGMD5"] for n in binaries):
        raise ValueError(f"expected only pinned dependencies for {cpv}")
    expected = {n: snapshot[n] for n in sorted({r[0] for r in base} | binaries.keys())}
    return dict(cpv=cpv, use=package["use"], package_use=package["package_use"],
                outputs=TARGETS[cpv], binaries=binaries, installed=expected,
                omitted=sorted(snapshot.keys() - expected.keys() - {cpv}))


def plans(cache, targets, online):
    def table(name, columns=None, key=None, values=()):
        name += ".parquet"
        path = fetch.obtain(cache / name, fetch.RELEASE + name, release.DIGESTS[name], online)
        # packages has a single row group with about 1 GiB of snapshot strings.
        wanted = pa.array(sorted(values)) if key else None
        for batch in pq.ParquetFile(path).iter_batches(batch_size=512, columns=columns):
            if key:
                batch = batch.filter(pc.is_in(batch[key], value_set=wanted))
            yield from batch.to_pylist()

    extra = EXTRA.union(*(BUILD_ONLY.get(cpv, set()) for cpv in targets))
    variants = defaultdict(set)
    runtime = {}
    columns = ["cpv", "base_sha256", "dependencies", "equal_use_substitutions", "outputs"]
    for job in table("runtime", columns=columns):
        if job["base_sha256"] != release.DIGESTS["base.tar"]:
            raise ValueError("wrong runtime base")
        if job["cpv"] in targets:
            if job["cpv"] in runtime:
                raise ValueError(f"duplicate runtime job for {job['cpv']}")
            runtime[job["cpv"]] = job
        for dep in job["dependencies"]:
            if dep["cpv"] in extra and dep["cpv"] not in job["equal_use_substitutions"]:
                variants[dep["cpv"], dep["use"]].add(dep["sha256"])

    columns = ["cpv", "build_ok", "tree_commit", "deps_exit", "restrict", "license",
               "dependencies", "use", "package_use"]
    packages = list(table("packages", columns, "cpv", targets))
    if sorted(row["cpv"] for row in packages) != sorted(targets):
        raise ValueError("missing or duplicate target")
    digests = {d["sha256"] for j in runtime.values() for d in j["dependencies"]}
    for hashes in variants.values():
        digests.update(hashes)
    digest = release.DIGESTS["base.tar"]
    objects = {r["sha256"]: r for r in table("objects", key="sha256", values=digests | {digest})}
    base = release.installed(fetch.unpack(cache / "base.tar", objects[digest], online))
    result = {}
    for pkg in packages:
        cpv = pkg["cpv"]
        plan = select(pkg, runtime[cpv], variants, base)
        for name, obj in plan["binaries"].items():
            h = obj["sha256"]
            if "url" in obj:
                path = fetch.obtain(cache / h, obj["url"], h, online)
            else:
                obj.update(objects[h])
                path = fetch.unpack(cache / h, obj, online)
            fetch.check(path, plan["installed"][name]["BINPKGMD5"], "md5")
        result[cpv] = plan
    return result


def package_dir(cpv):
    return re.split(r"-[0-9]", cpv, 1)[0]


def stage_tree(cache, tree, jobs):
    # Preserve the pinned eclasses, profile and Gentoo's thin Manifests.
    keep = {"profiles/", "eclass/", "licenses/", "metadata/layout.conf"}
    for cpv, job in jobs.items():
        keep.update(package_dir(n) + "/" for n in [cpv, *job["binaries"]])
    prefixes = tuple(keep)
    with tarfile.open(cache / "tree.tgz", "r|gz") as archive:
        for member in archive:
            member.name = member.name.partition("/")[2]
            if member.name.startswith(prefixes):
                archive.extract(member, tree, filter="data")


def stage_job(cache, dest, job, src, scripts):
    cpv = job["cpv"]
    seed = dest / cpv.replace("/", "__")
    src.stage(cpv, job["use"], seed)
    recipe = json.loads((seed / "recipe.json").read_text())
    if not recipe["archives"]:
        raise ValueError(f"empty source set for {cpv}")
    job["archives"] = recipe["archives"]
    for name, digest in recipe["files"].items():
        path = dest / "tree" / name
        if path.name == "Manifest":
            dist = [line for line in (seed / "tree" / name).read_text().splitlines()
                    if line.startswith("DIST ")]
            if not dist or dist != path.read_text().splitlines():
                raise ValueError(f"Manifest mismatch for {cpv}")
        else:
            fetch.check(path, digest)
    build = seed / "build"
    for script in scripts:
        if script.name != "filter.py":
            shutil.copyfile(script, build / script.name)
    for name, obj in job["binaries"].items():
        gpkg = cache / obj["sha256"]
        with tarfile.open(gpkg, "r:") as archive:
            prefix, marker = archive.next().name.split("/")
        if marker != "gpkg-1" or not re.fullmatch(re.escape(name.split("/")[1]) + r"-\d+", prefix):
            raise ValueError(f"unexpected GPKG name for {name}")
        directory = build / "binpkgs" / package_dir(name)
        directory.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(gpkg, directory / (prefix + ".gpkg.tar"))
    (build / "distfiles.sha256").write_text("".join(
        f"{a['sha256']}  {a['file']}\n" for a in job["archives"]))
    (build / "packages").write_text(cpv + "\n")
    (build / "outputs").write_text("\n".join(job["outputs"]) + "\n")
    (build / "package.use").write_text(job["package_use"])
    (build / "dependencies").write_text("".join(n + "\n" for n in sorted(job["binaries"])))
    (seed / "plan.json").write_text(json.dumps(job, indent=2, sort_keys=True) + "\n")
    print(f"{cpv}: {len(job['binaries'])} dependencies, "
          + " ".join(a["file"] for a in job["archives"]), flush=True)


def prepare(cache, targets, out):
    online = out is None
    if not targets or not set(targets) <= TARGETS.keys() or len(targets) != len(set(targets)):
        raise ValueError("supply distinct exact W35Wx CPVs")
    cache.mkdir(parents=True, exist_ok=True)
    scripts = pilot(cache, online)
    jobs = plans(cache, targets, online)
    src = sources.Release(cache, offline=not online)
    if online:
        with tempfile.TemporaryDirectory(dir=cache) as tmp:
            for cpv, job in jobs.items():
                src.stage(cpv, job["use"], Path(tmp) / cpv)
                print(f"cached {cpv}", flush=True)
        return
    out.mkdir()
    stage_tree(cache, out / "tree", jobs)
    for job in jobs.values():
        stage_job(cache, out, job, src, scripts)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("cpv", nargs="*")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--fetch", action="store_true")
    mode.add_argument("--stage", type=Path)
    args = parser.parse_args()
    prepare(args.cache, args.cpv or list(TARGETS), args.stage)
