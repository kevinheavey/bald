"""Stage only the five Arcade CPVs, using the verified public pilot and release."""
import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import pyarrow.parquet as pq

HERE = Path(__file__).resolve().parent
DEBUG = HERE.parents[1]
sys.path.insert(0, str(DEBUG))
import sources
from check_capture import DEFAULT, require
from retries.GameDeps.stage import INDEX, RELEASE, SHARD, SUMS, binary, check, obtain

PLANS = {path.removesuffix("/retry.json").replace("__", "/"): digest for digest, path in
         map(str.split, (HERE / "plans.sha256").read_text().splitlines())}
HEADERS = {
    "x11-base/xorg-proto-2025.1": (
        "xorgproto-2025.1.tar.xz", "https://www.x.org/releases/individual/proto/xorgproto-2025.1.tar.xz",
        "56898c716c0578df8a2d828c9c3e5c528277705c0484381a81960fe1a67668e8"),
    "dev-util/vulkan-headers-1.4.363.0": (
        "vulkan-headers-1.4.363.0.tar.gz",
        "https://codeload.github.com/KhronosGroup/Vulkan-Headers/tar.gz/refs/tags/vulkan-sdk-1.4.363.0",
        "4a078be12bef21cfebc09d878b77a63cff9d68f899254a0b00d0e37ef73e7f7e"),
}
EXTRA = {
    "games-arcade/abe-1.1-r2": {"CFLAGS": "-std=gnu17"},
    "games-arcade/methane-3.0.2": {"CXXFLAGS": "-include unistd.h"},
}
# Include the installed providers of indirect library inputs as well as the toolchain.
BASE_DEPS = ("app-arch/bzip2-", "dev-build/", "dev-libs/libffi-", "dev-libs/libpcre2-",
             "dev-util/pkgconf-", "sys-apps/portage-", "sys-apps/util-linux-", "sys-devel/binutils-",
             "sys-devel/gcc-16.", "sys-devel/gcc-config-", "sys-libs/glibc-", "sys-libs/ncurses-",
             "sys-libs/readline-", "sys-libs/zlib-")


def flags(cpv):
    extra = EXTRA.get(cpv, {})
    return {key: (DEFAULT + " " + extra.get(key, "")).strip() for key in ("CFLAGS", "CXXFLAGS")}


def plans(cache, targets, online, pins):
    for name, sha in INDEX.items():
        file = name + ".parquet"
        obtain(cache / file, RELEASE + file, sha, online)
    # Release failures (Abe and Methane) lack runtime rows. Look up providers
    # across jobs, requiring the installed binary identity, not just CPV and USE.
    providers = {}
    for line in (HERE / "providers").read_text().splitlines():
        name, md5, sha = line.split()
        require(md5 not in providers.setdefault(name, {}), f"duplicate provider for {name}")
        providers[name][md5] = sha
    hashes = {sha for variants in providers.values() for sha in variants.values()}
    objects = pq.read_table(cache / "objects.parquet", filters=[("sha256", "in", list(hashes))])
    locations = {o["sha256"]: o for o in objects.to_pylist()}
    runtime = pq.ParquetFile(cache / "runtime.parquet")
    offered = {(d["cpv"], d["use"], d["sha256"])
               for batch in runtime.iter_batches(256, columns=["dependencies"])
               for row in batch.to_pylist() for d in row["dependencies"] if d["sha256"] in hashes}
    rows = pq.read_table(cache / "packages.parquet", filters=[("cpv", "in", targets)])
    result = {}
    for row in rows.to_pylist():
        cpv = row["cpv"]
        require(row["tree_commit"] == pins["tree"] and row["deps_exit"] == 0, cpv)
        installed = dict(json.loads(row["dependencies"]))
        deps = {}
        for name in sorted(installed.keys() & providers.keys()):
            meta = installed[name]
            md5 = meta["BINPKGMD5"]
            sha = providers[name][md5]
            require((name, meta["USE"], sha) in offered, f"wrong variant for {cpv}: {name}")
            obj = locations[sha]
            deps[name] = dict(sha256=sha, md5=md5, use=meta["USE"], pack=obj["pack"],
                              offset=obj["offset"], size=obj["stored_size"])
        base = {name: dict(md5=m["BINPKGMD5"], use=m["USE"]) for name, m in installed.items()
                if name.startswith(BASE_DEPS)}
        headers = {name: HEADERS[name] for name in sorted(installed.keys() & HEADERS.keys())}
        result[cpv] = dict(cpv=cpv, use=row["use"], package_use=row["package_use"],
                           flags=flags(cpv), objects=deps, headers=headers, base=base,
                           tree=pins["tree"], base_tar_sha256=pins["base_tar_sha256"],
                           profile=pins["profile"], pilot=SHARD, pilot_sums=SUMS,
                           release_flags={k: row[k] for k in ("cflags", "cxxflags", "ldflags")},
                           release_build_ok=row["build_ok"])
    require(set(result) == set(targets) and len(result) == len(rows), "missing or duplicate CPV")
    return result


def pilot(cache, online):
    sums = obtain(cache / "pilot.sums", SHARD + "SHA256SUMS", SUMS, online)
    hashes = {n: h for h, n in map(str.split, sums.read_text().splitlines())}

    def helper(name):
        return obtain(cache / Path(name).name, SHARD + name, hashes[name], online)

    pins = json.loads(helper("provenance.json").read_bytes())
    require(pins["sources"] == sources.REV, "wrong source release")
    helpers = [helper("build/" + name) for name in ("configure.sh", "compile.sh")]
    for name, digest in pins["bald_scripts"].items():
        path = DEBUG.parent / name
        check(path, digest)
        helpers.append(path)
    base = cache / "base.tar"
    if online and not base.exists():
        pack = "data/pack-00004.tar"
        path = obtain(cache / "data_pack-00004.tar", RELEASE + pack, pins["release_files"][pack], True)
        tmp = cache / "base.part"
        with tmp.open("wb") as dest, subprocess.Popen(
            ["tar", "xOf", path, pins["base_tar_sha256"] + ".zst"], stdout=subprocess.PIPE
        ) as tar:
            subprocess.run(["zstd", "-dc", "--long=27"], stdin=tar.stdout, stdout=dest, check=True)
            require(tar.wait() == 0, "base extraction failed")
        check(tmp, pins["base_tar_sha256"])
        tmp.replace(base)
    check(base, pins["base_tar_sha256"])
    tree = obtain(cache / "tree.tgz", "https://codeload.github.com/gentoo/gentoo/tar.gz/"
                  + pins["tree"], pins["tree_archive_sha256"], online)
    return pins, helpers, helper("build/filter.py"), tree


def package(cpv):
    return re.split("-[0-9]", cpv, 1)[0]


def prepare(cache, out, targets, online):
    pins, helpers, filter_script, tree = pilot(cache, online)
    builds = plans(cache, targets, online, pins)
    release = sources.Release(cache / "cache", not online)
    shutil.copy(filter_script, out)
    capture = out / "capture.sh"
    subprocess.run([sys.executable, "-B", DEBUG / "capture_archives.py", "--out", capture], check=True)
    dirs = {"profiles", "eclass", "licenses", "metadata/layout.conf"}
    for cpv, plan in builds.items():
        dirs.update(package(name) for name in [cpv, *plan["objects"], *plan["headers"]])
    repo = out / "tree"
    repo.mkdir()
    subprocess.run(["tar", "xzf", tree, "-C", repo, "--strip-components=1",
                    *(f'gentoo-{pins["tree"]}/{d}' for d in sorted(dirs))], check=True)
    for cpv, plan in builds.items():
        src = out / "sources" / cpv
        release.stage(cpv, plan["use"], src)
        recipe = json.loads((src / "recipe.json").read_bytes())
        for name, digest in recipe["files"].items():
            if name.endswith("/Manifest"):
                lines = (src / "tree" / name).read_bytes().splitlines(True)
                require((repo / name).read_bytes() == b"".join(s for s in lines if s.startswith(b"DIST ")),
                        f"wrong tree Manifest for {cpv}")
            else:
                check(repo / name, digest)
        seed = out / cpv.replace("/", "__")
        shutil.copytree(src / "build", seed)
        retry = seed / "retry.json"
        retry.write_text(json.dumps(dict(plan, recipe=recipe), indent=2, sort_keys=True) + "\n")
        check(retry, PLANS[cpv])
        for script in [*helpers, capture, HERE / "guest.sh", HERE / "relink.py",
                       DEBUG / "check_capture.py", DEBUG.parent / "replay.py"]:
            shutil.copy(script, seed)
        for key, extra in EXTRA.get(cpv, {}).items():
            helper = seed / "compile.sh"
            text = helper.read_text()
            marker = f'{key}="%s"'
            require(text.count(marker) == 1, "unexpected pilot compile script")
            helper.write_text(text.replace(marker, f'{key}="%s {extra}"'))
        for name, dep in plan["objects"].items():
            dest = seed / "binpkgs" / (name + ".gpkg.tar")
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(binary(cache, dep, online), dest)
        for name, (file, url, sha) in plan["headers"].items():
            path = obtain(cache / file, url, sha, online)
            lines = (repo / package(name) / "Manifest").read_text().splitlines()
            entry, = (s.split() for s in lines if s.startswith(f"DIST {file} "))
            check(path, entry[entry.index("SHA512") + 1], "sha512")
            shutil.copy(path, seed)
        (seed / "packages").write_text(cpv + "\n")
        (seed / "package.use").write_text(plan["package_use"])
        print(cpv, len(plan["objects"]), "binary dependencies", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("cpv", nargs="*")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--fetch", action="store_true")
    mode.add_argument("--stage", type=Path)
    args = parser.parse_args()
    targets = args.cpv or list(PLANS)
    if set(targets) - PLANS.keys() or len(targets) != len(set(targets)):
        parser.error("expected distinct exact Arcade CPVs")
    if args.fetch:
        args.cache.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=args.cache) as tmp:
            prepare(args.cache, Path(tmp), targets, True)
    else:
        args.stage.mkdir()
        prepare(args.cache, args.stage, targets, False)
