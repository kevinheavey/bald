"""Fetch pinned Window inputs or assemble fresh seeds entirely from a local cache."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile

import pyarrow.parquet as pq

HERE = Path(__file__).resolve().parent
DEBUG = HERE.parents[1]
sys.path.insert(0, str(DEBUG))
import retry_plan
import sources
from retries.GlibDeps.stage import PILOT, RELEASE, SUMS, check, obtain, unpack
from retries.Qt.retry_qt import join

# SHA-256 of sources.py recipe.json with the release target's exact enabled USE.
TARGETS = {
    "x11-plugins/wmbattery-2.56": "ffadf96d7750432c7eb8043a676656f7aeb38431f52e716ec12c9074a6d5111d",
    "x11-plugins/wmclockmon-1.0.0": "79a4f4d875c65d353b300d33f0cc62527852d2318ae1addce3385c3bbed541d1",
    "x11-plugins/wmfire-1.2.7": "e88fb0eaaede56a662c68aff35d4ddd4db500299ce5c16206e61c944728f674e",
    "x11-plugins/wmforkplop-0.9.3-r3": "9487cdf4c7a9612f740e75cc8ad68ca8c4f25309e995680477fc41210b2b06c4",
    "x11-plugins/wmweather+-2.18-r1": "49ed15087b4c0dd35ad4cba2356f23ca9668fed06b04f8c8c5769c519989e24a",
}
PROTO = "x11-base/xorg-proto-2025.1"
HEADERS = "xorgproto-2025.1.tar.xz"
HEADER_SHA = "56898c716c0578df8a2d828c9c3e5c528277705c0484381a81960fe1a67668e8"
GTK = "x11-libs/gtk+-3.24.52"
MIME = "x11-misc/shared-mime-info-2.5.1"
MIME_FILE = "distfiles/2f/shared-mime-info-2.5.1.tar.bz2"
MIME_SHA = "b75b420da9b0be9a3d99b1bee6ed87957b56ab54583ac1a97fbd0dc98ddddb25"
GLVND = "media-libs/libglvnd-1.7.0"
# runtime.parquet, app-accessibility/kontrast-26.08.3, also in both GTK build snapshots.
GLVND_SHA = "8eb76fb37b869a02e61beaaef100e7a3730fc219dcd4a741d4d27cdb4ddf9736"
BASE_TOOLS = ("sys-apps/portage-3.0.83-r1", "sys-devel/gcc-16.2.1_p20260926",
              "sys-devel/binutils-2.47", "sys-libs/glibc-2.43-r7", "dev-util/pkgconf-3.0.7",
              "net-misc/curl-8.23.0-r1")


def rows(cache, name, key, values, online):
    file = name + ".parquet"
    path = obtain(cache / file, RELEASE + file, retry_plan.DIGESTS[file], online)
    data = pq.read_table(path, filters=[(key, "in", list(values))]).to_pylist()
    index = {r[key]: r for r in data}
    if len(index) != len(data) or index.keys() != set(values):
        raise ValueError(f"missing or duplicate {name} rows")
    return index


def resolve(cache, targets, pins, online):
    packages = rows(cache, "packages", "cpv", targets, online)
    runtime = rows(cache, "runtime", "cpv", targets, online)
    base = pins["base_tar_sha256"]
    digests = {d["sha256"] for row in runtime.values() for d in row["dependencies"]}
    objects = rows(cache, "objects", "sha256", digests | {base, GLVND_SHA}, online)
    unpack(cache / "base.tar", objects[base], online)
    plans = {}
    binaries = {}
    for cpv in targets:
        build, job = packages[cpv], runtime[cpv]
        # The two FreeType builds differ in USE. Never deduplicate by CPV.
        deps = join(build, job, objects, pins)
        installed = dict(json.loads(build["dependencies"]))
        support = {PROTO: installed[PROTO]["USE"]}
        if GTK in deps:
            # Private pkg-config dependencies of gdk-pixbuf and epoxy.
            support[MIME] = installed[MIME]["USE"]
            deps[GLVND] = dict(objects[GLVND_SHA], **installed[GLVND])
        for dep in deps.values():
            binaries[dep["sha256"]] = dep
        plans[cpv] = dict(use=build["use"], package_use=build["package_use"],
                          accept_keywords=build["accept_keywords"], providers=deps,
                          base_tools={name: installed[name] for name in BASE_TOOLS},
                          support=support,
                          outputs=sorted(Path(o["path"]).name for o in job["outputs"]))

    def fetch(dep):
        unpack(cache / dep["sha256"], dict(dep, md5=dep["BINPKGMD5"]), online)

    with ThreadPoolExecutor(4) as pool:
        list(pool.map(fetch, binaries.values()))
    return plans


def check_recipe(stage, tree, cpv):
    recipe = json.loads(check(stage / "recipe.json", TARGETS[cpv]).read_bytes())
    for name, digest in recipe["files"].items():
        if name.endswith("/Manifest"):
            # The source mirror adds checksums for the ebuild and auxiliary files.
            lines = (stage / "tree" / name).read_bytes().splitlines(keepends=True)
            if (tree / name).read_bytes() != b"".join(s for s in lines if s.startswith(b"DIST ")):
                raise ValueError(f"{name}: DIST mismatch")
        else:
            check(tree / name, digest)
    return recipe


def prepare(cache, out, targets, online):
    sums = obtain(cache / "SHA256SUMS", PILOT + "SHA256SUMS", SUMS, online)
    hashes = {n: h for h, n in map(str.split, sums.read_text().splitlines())}

    def helper(name):
        return obtain(cache / Path(name).name, PILOT + name, hashes[name], online)

    pins = json.loads(helper("provenance.json").read_bytes())
    if (pins["sources"] != sources.REV or pins["tree"] != retry_plan.TREE
            or pins["base_tar_sha256"] != retry_plan.DIGESTS["base.tar"]):
        raise ValueError("wrong pilot inputs")
    shutil.copyfile(helper("build/filter.py"), out / "filter.py")
    scripts = [helper("build/compile.sh"), helper("build/configure.sh"),
               HERE / "guest.sh", HERE / "verify.py", DEBUG / "check_capture.py",
               DEBUG.parent / "replay.py"]
    for name, digest in pins["bald_scripts"].items():
        scripts.append(check(DEBUG.parent / name, digest))
    capture = out / "capture.sh"
    subprocess.run([sys.executable, "-B", DEBUG / "capture_archives.py", "--out", capture],
                   check=True)
    scripts.append(capture)
    tree = obtain(cache / "tree.tgz", "https://codeload.github.com/gentoo/gentoo/tar.gz/"
                  + pins["tree"], pins["tree_archive_sha256"], online)
    headers = obtain(cache / HEADERS, "https://xorg.freedesktop.org/archive/individual/proto/"
                     + HEADERS, HEADER_SHA, online)
    plans = resolve(cache, targets, pins, online)
    names = set(targets)
    for plan in plans.values():
        names.update(plan["support"])
        names.update(plan["providers"])
    dirs = tuple(re.split(r"-[0-9]", name, 1)[0] + "/" for name in sorted(names))
    keep = ("profiles/", "eclass/", "licenses/", "metadata/layout.conf") + dirs
    with tarfile.open(tree, "r|gz") as src:
        for member in src:
            member.name = member.name.partition("/")[2]
            if member.name.startswith(keep):
                src.extract(member, out / "tree", filter="data")

    release = sources.Release(cache, offline=not online)
    for cpv, plan in plans.items():
        stage = out / "sources" / cpv
        release.stage(cpv, plan["use"], stage)
        recipe = check_recipe(stage, out / "tree", cpv)
        seed = out / cpv.replace("/", "__")
        shutil.copytree(stage / "build", seed)
        shutil.copyfile(headers, seed / "distfiles" / HEADERS)
        if MIME in plan["support"]:
            cfg, = [r for r in release.configs[MIME] if r["use"] == plan["support"][MIME]]
            if cfg["files"] != [MIME_FILE] or release.sources[MIME, MIME_FILE]["sha256"] != MIME_SHA:
                raise ValueError("wrong shared-mime-info source")
            check(out / "tree" / cfg["ebuild"].removeprefix("gentoo/"), cfg["ebuild_sha256"])
            shutil.copy(release.get(MIME_FILE, MIME_SHA), seed / "distfiles")
        for path in scripts:
            shutil.copyfile(path, seed / path.name)
        for name, dep in plan["providers"].items():
            dest = seed / "binpkgs" / (name + ".gpkg.tar")
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(cache / dep["sha256"], dest)
        (seed / "packages").write_text(cpv + "\n")
        (seed / "package.use").write_text(plan["package_use"])
        plan.update(recipe=recipe, tree=pins["tree"], base=pins["base_tar_sha256"],
                    release=retry_plan.REVISION, pilot=retry_plan.PILOT)
        (seed / "plan.json").write_text(json.dumps(plan, indent=2, sort_keys=True) + "\n")
        print(cpv, len(plan["providers"]), "providers,", ", ".join(plan["outputs"]), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("cpv", nargs="*")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--fetch", action="store_true")
    mode.add_argument("--stage", type=Path)
    args = parser.parse_args()
    targets = args.cpv or list(TARGETS)
    if len(set(targets)) != len(targets) or set(targets) - TARGETS.keys():
        parser.error("expected distinct exact W33Window CPVs")
    if args.fetch:
        args.cache.mkdir(exist_ok=True, parents=True)
        with tempfile.TemporaryDirectory(dir=args.cache) as tmp:
            prepare(args.cache, Path(tmp), targets, True)
    else:
        args.stage.mkdir()
        prepare(args.cache, args.stage, targets, False)


if __name__ == "__main__":
    main()
