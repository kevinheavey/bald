"""Fetch QtOffice inputs anonymously or prepare Docker seeds strictly offline."""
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
from check_capture import require
from retries.WindowDeps.retry import check, fetch
from retry_plan import DIGESTS, PILOT, REVISION, SOURCES, TREE
import sources

URL = f"https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/{REVISION}/"
SUMS = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"
FOCUS = "app-editors/focuswriter-1.8.10"
PDF = "app-text/qpdfview-0.5_p20240423"
QPS = "x11-misc/qps-2.13.0"
VYM = "x11-misc/vym-2.9.568"
QDIR = "sys-apps/qdirstat-2.0"
TARGETS = {
    FOCUS: ("focuswriter",),
    PDF: ("qpdfview", "libqpdfview_pdf.so", "libqpdfview_image.so"),
    QDIR: ("qdirstat",),
    QPS: ("qps",),
    VYM: ("vym",),
}
# SHA-256 of the sorted retry.json, including all source and binary identities.
PLANS = {
    FOCUS: "cff75ddaec145412b638a9d27ad20c49141e2ea90c3515fb8eac9ecf9b14dc70",
    PDF: "44e3de259a8ff8fb59a2ea8b1255f778e21598ca50fc5d61ec4347018e5cdd19",
    QDIR: "5e5d4523b6dedc7a1132d98e29e8074ab9f0373751b9d4b089e916eaa35feed0",
    QPS: "026de909e921e518b2bb2e20d8eb7d7eebd01e18ed6ff7773671216a24ad4767",
    VYM: "1c42edd81af839acf7cf07b2408e35c9093fe805dc912f66de54f04e27b7b62f",
}
DIFFPDF = "app-text/diffpdf-2.1.3-r4"
TEXWORKS = "app-editors/texworks-0.6.11"
KONTRAST = "app-accessibility/kontrast-26.08.3"
GL_DEPS = ("media-libs/libglvnd-1.7.0", "x11-libs/libXext-1.3.7")
SUPPORT = {
    "dev-util/lxqt-build-tools-2.4.0": (
        "https://github.com/lxqt/lxqt-build-tools/releases/download/2.4.0/lxqt-build-tools-2.4.0.tar.xz",
        "14999ff954e820a23af44389b9f7c65f9e58b2f1c0a559f0badd38f9b459aee6"),
    "x11-base/xorg-proto-2025.1": (
        "https://xorg.freedesktop.org/archive/individual/proto/xorgproto-2025.1.tar.xz",
        "56898c716c0578df8a2d828c9c3e5c528277705c0484381a81960fe1a67668e8"),
}


def providers(build, runtime, gl_build=None):
    """Require the target snapshot except for the two explicit qpdfview additions."""
    cpv = build["cpv"]
    require(build["tree_commit"] == TREE and build["deps_exit"] == 0
            and build["build_ok"] == (cpv != PDF), f"unexpected release build {cpv}")
    installed = dict(json.loads(build["dependencies"]))
    selected = {}

    def take(source, only=None, snapshot=installed):
        row = runtime[source]
        require(row["base_sha256"] == DIGESTS["base.tar"] and not row["equal_use_substitutions"],
                f"unverified runtime snapshot {source}")
        for dep in row["dependencies"]:
            name = dep["cpv"]
            if only and name != only:
                continue
            meta = snapshot[name]
            require(name not in selected and meta["USE"] == dep["use"] and meta["BINPKGMD5"],
                    f"mismatched provider {name}")
            selected[name] = dict(meta, sha256=dep["sha256"], source=source)
        require(not only or only in selected, f"missing {only} from {source}")

    if cpv == PDF:
        # Both release builds failed. DiffPDF has the same Qt and Poppler variants.
        take(DIFFPDF)
        take(VYM, "dev-qt/qtsvg-6.11.3")
        # libQt6Svg.prl names libGLX.so and libOpenGL.so even with QtBase[-opengl].
        require(gl_build["cpv"] == KONTRAST and gl_build["tree_commit"] == TREE
                and gl_build["build_ok"], "wrong GL provider snapshot")
        gl = dict(json.loads(gl_build["dependencies"]))
        for name in GL_DEPS:
            require(name not in installed, f"unexpected GL dependency {name}")
            take(KONTRAST, name, gl)
    else:
        take(cpv)
    if cpv != QDIR:
        take(TEXWORKS, "dev-qt/qttools-6.11.3")
    return selected


def pilot_inputs(cache, out, online):
    def pilot(name, sha):
        return fetch(cache / Path(name).name, URL + PILOT + "/" + name, sha, online)

    sums = pilot("SHA256SUMS", SUMS)
    hashes = {n: h for h, n in map(str.split, sums.read_text().splitlines())}
    pins = json.loads(pilot("provenance.json", hashes["provenance.json"]).read_bytes())
    require(pins["tree"] == TREE and pins["base_tar_sha256"] == DIGESTS["base.tar"]
            and pins["sources"] == SOURCES == sources.REV, "pilot mismatch")
    scripts = [pilot(n, hashes[n]) for n in ("build/compile.sh", "build/capture.sh", "build/configure.sh")]
    shutil.copyfile(pilot("build/filter.py", hashes["build/filter.py"]), out / "filter.py")
    for name, sha in pins["bald_scripts"].items():
        scripts.append(check(DEBUG.parent / name, sha))

    return scripts, pins["tree_archive_sha256"]


def binary_inputs(cache, targets, online):
    def rows(name, key, values):
        path = fetch(cache / name, URL + name, DIGESTS[name], online)
        table = pq.read_table(path, filters=[(key, "in", list(values))])
        result = {r[key]: r for r in table.to_pylist()}
        require(len(result) == len(table) == len(values), f"missing or duplicate {name} rows")
        return result

    builds = rows("packages.parquet", "cpv", set(targets) | ({KONTRAST} if PDF in targets else set()))
    donors = {DIFFPDF, KONTRAST, VYM} if PDF in targets else set()
    if set(targets) - {QDIR}:
        donors.add(TEXWORKS)
    runtime = rows("runtime.parquet", "cpv", (set(targets) - {PDF}) | donors)
    jobs = {c: providers(builds[c], runtime, builds.get(KONTRAST)) for c in targets}
    digests = {p["sha256"] for job in jobs.values() for p in job.values()}
    base = DIGESTS["base.tar"]
    objects = rows("objects.parquet", "sha256", digests | {base})

    def download(sha):
        obj = objects[sha]
        path = cache / ("base.tar" if sha == base else sha)
        fetch(path, URL + obj["pack"], sha, online, obj)
        require(path.stat().st_size == obj["size"], f"wrong size {sha}")

    with ThreadPoolExecutor(4) as pool:
        list(pool.map(download, objects))

    return builds, jobs


def extract_tree(tree, dest, jobs):
    names = set(jobs) | {n for deps in jobs.values() for n in deps}
    if QPS in jobs:
        names.update(SUPPORT)
    keep = ("profiles/", "eclass/", "licenses/", "metadata/layout.conf")
    keep += tuple(re.split(r"-[0-9]", n, 1)[0] + "/" for n in names)
    with tarfile.open(tree, "r|gz") as archive:
        for member in archive:
            member.name = member.name.removeprefix("gentoo-" + TREE + "/")
            if member.name.startswith(keep):
                archive.extract(member, dest, filter="data")


def write_seed(cache, out, online, release, scripts, build, deps):
    cpv = build["cpv"]
    src = out / "sources" / cpv
    release.stage(cpv, build["use"], src)
    recipe = json.loads((src / "recipe.json").read_bytes())
    for name in recipe["files"]:
        expected = (src / "tree" / name).read_bytes()
        if name.endswith("/Manifest"):
            # The tree has thin Manifests, the source mirror has full ones.
            expected = b"".join(s for s in expected.splitlines(True) if s.startswith(b"DIST "))
        require((out / "tree" / name).read_bytes() == expected, f"tree mismatch {name}")
    seed = out / "seeds" / cpv.replace("/", "__")
    shutil.copytree(src / "build", seed)
    for script in [*scripts, HERE / "guest.sh"]:
        shutil.copyfile(script, seed / script.name)
    (seed / "packages").write_text(cpv + "\n")
    (seed / "outputs").write_text("\n".join(TARGETS[cpv]) + "\n")
    (seed / "package.use").write_text(build["package_use"])
    plan = dict(recipe=recipe, providers=deps, release=REVISION, pilot=PILOT,
                tree=TREE, base=DIGESTS["base.tar"], use=build["use"])
    if cpv == VYM:
        include = seed / "vym.cmake"
        shutil.copyfile(HERE / include.name, include)
        plan["cmake_include_sha256"] = hashlib.sha256(include.read_bytes()).hexdigest()
    if cpv == QPS:
        installed = dict(json.loads(build["dependencies"]))
        plan["support"] = {}
        for name, (url, sha) in SUPPORT.items():
            file = url.rsplit("/", 1)[1]
            archive = fetch(cache / file, url, sha, online)
            shutil.copyfile(archive, seed / "distfiles" / file)
            plan["support"][name] = dict(sha256=sha, url=url, use=installed[name]["USE"])
        (seed / "support").write_text("".join(f"={name}\n" for name in SUPPORT))
    for name, dep in deps.items():
        dest = seed / "binpkgs" / (name + ".gpkg.tar")
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(check(cache / dep["sha256"], dep["sha256"], dep["BINPKGMD5"]), dest)
    (seed / "retry.json").write_text(json.dumps(plan, indent=2, sort_keys=True) + "\n")
    check(seed / "retry.json", PLANS[cpv])
    print(cpv, len(deps), "binary packages", flush=True)


def prepare(cache, out, targets, online):
    scripts, tree_sha = pilot_inputs(cache, out, online)
    builds, jobs = binary_inputs(cache, targets, online)
    tree = fetch(cache / "tree.tgz", "https://codeload.github.com/gentoo/gentoo/tar.gz/" + TREE,
                 tree_sha, online)
    extract_tree(tree, out / "tree", jobs)
    release = sources.Release(cache, not online)
    for cpv, deps in jobs.items():
        write_seed(cache, out, online, release, scripts, builds[cpv], deps)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("cpv", nargs="*")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--fetch", action="store_true")
    mode.add_argument("--stage", type=Path)
    args = parser.parse_args()
    targets = args.cpv or list(TARGETS)
    if set(targets) - TARGETS.keys() or len(set(targets)) != len(targets):
        parser.error("supply distinct exact QtOffice CPVs")
    if args.fetch:
        args.cache.mkdir(exist_ok=True, parents=True)
        with tempfile.TemporaryDirectory(dir=args.cache) as tmp:
            prepare(args.cache, Path(tmp), targets, True)
    else:
        args.stage.mkdir()
        prepare(args.cache, args.stage, targets, False)
