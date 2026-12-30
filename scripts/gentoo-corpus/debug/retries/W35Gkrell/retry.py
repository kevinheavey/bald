"""Fetch public W35 inputs, or verify the same pins and stage a Docker seed offline."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
DEBUG = HERE.parents[1]
sys.path.insert(0, str(DEBUG))
import retry_plan as release
from retries.GlibDeps import stage

TARGETS = {
    "x11-plugins/gkrellaclock-0.3.4-r2": "gkrellaclock.so",
    "x11-plugins/gkrellfire-0.4.2-r2": "gkrellfire.so",
    "x11-plugins/gkrellm-bluez-0.2-r3": "gkrellmbluez.so",
    "x11-plugins/gkrellmss-2.6-r5": "gkrellmss.so",
    "x11-plugins/gkrellmwireless-2.0.3-r3": "wireless.so",
    "x11-plugins/gkrellshoot-0.4.4-r5": "gkrellshoot.so",
}
COMMON = "x11-plugins/gkrellshoot-0.4.4-r5"
BLUEZ = "net-wireless/bluez-5.87"
SOUND = ("media-libs/alsa-lib-1.2.16.1", "sci-libs/fftw-3.3.10-r1")
EXTRA = {
    "x11-plugins/gkrellm-bluez-0.2-r3": [BLUEZ],
    "x11-plugins/gkrellmss-2.6-r5": list(SOUND),
}
# Use the 26 runtime dependencies of gkrellshoot plus these exact build providers.
DONORS = {
    "app-misc/qlcplus-4.14.4": [*SOUND, "media-libs/libjpeg-turbo-3.1.4.1",
                              "x11-libs/libICE-1.1.2", "x11-libs/libSM-1.2.6"],
    "app-arch/file-roller-44.7": ["dev-libs/gobject-introspection-1.86.0-r1"],
    "app-mobilephone/sobexsrv-1.0.1-r3": [BLUEZ],
}
GKRELLM = "app-admin/gkrellm-2.5.1"
MIME = "x11-misc/shared-mime-info-2.5.1"
GLIB = "dev-libs/glib-2.88.4-r1"
GLIB_UTILS = "dev-util/glib-utils-2.88.4"
XML = "dev-perl/XML-Parser-2.470.0-r1"
# These four distfiles are absent from the sources table. Portage also checks
# their BLAKE2B and SHA512 against the pinned tree's Manifests.
MIRROR = {
    "x11-base/xorg-proto-2025.1": ("xorgproto-2025.1.tar.xz",
        "56898c716c0578df8a2d828c9c3e5c528277705c0484381a81960fe1a67668e8"),
    "dev-perl/Devel-CheckLib-1.160.0-r1": ("Devel-CheckLib-1.16.tar.gz",
        "869d38c258e646dcef676609f0dd7ca90f085f56cf6fd7001b019a5d5b831fca"),
    "dev-util/intltool-0.51.0-r3": ("intltool-0.51.0.tar.gz",
        "67c74d94196b153b774ab9f89b2fa6c6ba79352407037c8c14d5aeb334e959cd"),
    "dev-python/docutils-0.23": ("docutils-0.23.tar.gz",
        "746f5060322511280a1e50eb76846ed6bf2342984b2ac04dc42caa1a8d78799e"),
}
SOURCE = "https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/resolve/" + release.SOURCES + "/"


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def one(items):
    item, = items
    return item


def binary_plan(snapshots, runtime, objects):
    selected = {}
    providers = {COMMON: [d["cpv"] for d in runtime[COMMON]["dependencies"]], **DONORS}
    require(len(providers[COMMON]) == 26, "wrong common closure")
    for donor, cpvs in providers.items():
        row = runtime[donor]
        require(row["base_sha256"] == release.DIGESTS["base.tar"], "wrong runtime base")
        for name in cpvs:
            candidate = one(d for d in row["dependencies"] if d["cpv"] == name)
            require(name not in row["equal_use_substitutions"] and name not in selected,
                    f"substituted or duplicate {name}")
            dep = snapshots[donor][name]
            require(release.flags(candidate["use"]) == release.flags(dep["USE"]), name)
            sha = candidate["sha256"]
            obj = objects[sha]
            md5 = dep["BINPKGMD5"]
            if name == BLUEZ:
                # The published GPKG has a sanitized environment (<kernel-release>).
                # Keep the original identity and independently pin the public bytes.
                require(sha == "b6438b531304f0fe7d1f7401639b1642e8f4bef1239a6972923ba3d2eb7bb81d"
                        and md5 == "45bf759f51dce60bd7756e24d1f24e01", "unknown BlueZ build")
                md5 = "1b574336074fbd5310099c4d31ea998f"
            selected[name] = dict(**obj, **dep, donor=donor, md5=md5)
    return selected


def plan(cache, online):
    import pyarrow.parquet as pq

    def table(name, key, values, columns=None):
        file = name + ".parquet"
        base = SOURCE if name in ("configurations", "sources") else stage.RELEASE
        path = stage.obtain(cache / file, base + file, release.DIGESTS[file], online)
        return pq.read_table(path, columns=columns, filters=[(key, "in", list(values))]).to_pylist()

    jobs = table("packages", "cpv", [*TARGETS, *DONORS],
                 ["cpv", "use", "deps_exit", "dependencies", "package_use", "tree_commit"])
    snapshots = {}
    for job in jobs:
        name = job["cpv"]
        require(job["deps_exit"] == 0 and job["tree_commit"] == release.TREE, name)
        deps = json.loads(job["dependencies"])
        snapshots[name] = dict(deps)
        require(len(snapshots[name]) == len(deps), f"duplicate dependency in {name}")
    run = {r["cpv"]: r for r in table("runtime", "cpv", [COMMON, *DONORS])}
    needed = {d["sha256"] for row in run.values() for d in row["dependencies"]}
    objects = {o["sha256"]: o for o in table("objects", "sha256", needed)}
    binaries = binary_plan(snapshots, run, objects)
    support = {c: snapshots[COMMON][c] for c in [GKRELLM, MIME, GLIB_UTILS, XML, *MIRROR]}
    common = sorted(binaries.keys() - {BLUEZ, *SOUND})
    # Check the base VDB, too. Record the exact subset omitted by --nodeps.
    base = {name: dict(USE=use, SLOT=slot, BINPKGMD5=md5, BUILD_TIME=built)
            for name, use, slot, md5, built in release.installed(cache / "base.tar")}
    require(len(base) == 304 and not base.keys() & (support.keys() | binaries.keys()),
            "unexpected base packages")
    targets = {}
    for cpv, output in TARGETS.items():
        row = one(r for r in jobs if r["cpv"] == cpv)
        require(not any(n.startswith("dev-util/itstool-") for n in snapshots[cpv]), cpv)
        selected = [*base, *common, *EXTRA.get(cpv, []), *support]
        for name in selected:
            dep = base.get(name) or support.get(name) or binaries[name]
            require(release.identity(name, dep) == release.identity(name, snapshots[cpv][name]),
                    f"wrong {name} variant for {cpv}")
        omitted = sorted(snapshots[cpv].keys() - set(selected) - {cpv})
        targets[cpv] = dict(output=output, use=row["use"], extra=EXTRA.get(cpv, []), omitted=omitted)
    package_use = one({r["package_use"] for r in jobs if r["cpv"] in TARGETS})

    archives = source_plan(table, snapshots[COMMON], targets)
    return dict(revision=release.REVISION, sources_revision=release.SOURCES, pilot=release.PILOT,
                base_tar_sha256=release.DIGESTS["base.tar"], tree=release.TREE, targets=targets,
                base=base, common=common, binaries=binaries, support=support, package_use=package_use,
                archives=archives)


def source_plan(table, snapshot, targets):
    names = [*TARGETS, GKRELLM, MIME, XML, GLIB]
    configs = table("configurations", "cpv", names)
    sources = table("sources", "cpv", names)
    archives = {}
    for cpv in names:
        use = set((targets[cpv]["use"] if cpv in targets else snapshot[cpv]["USE"]).split())
        # Only the top-level server configuration is indexed. Rebuild with X
        # from that same ebuild and archive using the plugin snapshot.
        if cpv == GKRELLM:
            use.remove("X")
        config = one(r for r in configs if r["cpv"] == cpv and set(r["use"].split()) == use)
        file = one(f for f in config["files"] if cpv != GLIB or "/glib-" in f)
        src = one(r for r in sources if r["cpv"] == cpv and r["file"] == file)
        key = GLIB_UTILS if cpv == GLIB else cpv
        archives[key] = dict(file=Path(file).name, url=SOURCE + file, sha256=src["sha256"], size=src["size"])
        if key == cpv:
            archives[key].update(ebuild=config["ebuild"].removeprefix("gentoo/"),
                                 ebuild_sha256=config["ebuild_sha256"])
    for name, (file, digest) in MIRROR.items():
        bucket = hashlib.blake2b(file.encode()).hexdigest()[:2]
        archives[name] = dict(file=file, url=f"https://distfiles.gentoo.org/distfiles/{bucket}/{file}",
                              sha256=digest)
    return archives


def prepare(cache, out):
    online = out is None
    if online:
        cache.mkdir(parents=True, exist_ok=True)
    require(stage.PILOT.endswith(f"/{release.REVISION}/{release.PILOT}/"), "wrong pilot")
    sums = stage.obtain(cache / "SHA256SUMS", stage.PILOT + "SHA256SUMS", stage.SUMS, online)
    hashes = {name: digest for digest, name in map(str.split, sums.read_text().splitlines())}

    def pilot(name):
        return stage.obtain(cache / Path(name).name, stage.PILOT + name, hashes[name], online)

    pins = json.loads(pilot("provenance.json").read_bytes())
    require(pins["tree"] == release.TREE and pins["sources"] == release.SOURCES
            and pins["base_tar_sha256"] == release.DIGESTS["base.tar"] == stage.PINS["base"]["sha256"],
            "pilot mismatch")
    pilot("build/filter.py")
    scripts = [pilot("build/configure.sh"), pilot("build/compile.sh")]
    for name, digest in pins["bald_scripts"].items():
        scripts.append(stage.check(DEBUG.parent / name, digest))
    tree = stage.obtain(cache / "tree.tgz", "https://codeload.github.com/gentoo/gentoo/tar.gz/"
                        + pins["tree"], pins["tree_archive_sha256"], online)
    stage.unpack(cache / "base.tar", stage.PINS["base"], online)
    inputs = plan(cache, online)
    inputs["linker_sha256"] = pins["linker_sha256"]

    def binary(item):
        path = stage.unpack(cache / item["sha256"], item, online)
        require(path.stat().st_size == item["size"], "wrong binary size")

    with ThreadPoolExecutor(4) as pool:
        list(pool.map(binary, inputs["binaries"].values()))
    for item in inputs["archives"].values():
        path = stage.obtain(cache / item["file"], item["url"], item["sha256"], online)
        require(path.stat().st_size == item.get("size", path.stat().st_size), item["file"])
    if online:
        return

    out.mkdir()
    seed = out / "seed"
    (seed / "distfiles").mkdir(parents=True)
    (seed / "binpkgs").mkdir()
    for file in [tree, *scripts, HERE / "prepare.sh", HERE / "target.sh", HERE / "gkrellmss.patch"]:
        shutil.copyfile(file, seed / file.name)
    subprocess.run([sys.executable, DEBUG / "capture_archives.py", "--out", seed / "capture.sh"],
                   check=True)
    (seed / "inputs.json").write_text(json.dumps(inputs, sort_keys=True, indent=2) + "\n")
    (seed / "packages").write_text("".join(c + "\n" for c in TARGETS))
    (seed / "package.use").write_text(inputs["package_use"])
    for item in inputs["archives"].values():
        shutil.copyfile(cache / item["file"], seed / "distfiles" / item["file"])
    for name, item in inputs["binaries"].items():
        dest = seed / "binpkgs" / (name + ".gpkg.tar")
        dest.parent.mkdir(exist_ok=True)
        shutil.copyfile(cache / item["sha256"], dest)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--fetch", action="store_true")
    mode.add_argument("--stage", type=Path)
    args = parser.parse_args()
    prepare(args.cache, args.stage)
    print("Verified W35Gkrell inputs", args.cache)
