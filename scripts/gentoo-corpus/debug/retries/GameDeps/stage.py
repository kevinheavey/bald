"""Resolve GameDeps from verified public indexes, then stage without network."""
import argparse
import hashlib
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
sys.path.insert(0, str(HERE.parents[1]))
import sources

ROOT = "https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/"
RELEASE = ROOT + "74401795299e7be1654b8dd0f72a8b41ab0f639e/"
SHARD = RELEASE + "gentoo-debug/recovery-20261230/w001/part-01/"
SUMS = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"
INDEX = {
    "packages": "5a1cf236ec31604aab5a8f4d89249a40b5620f6223e36fd30e1b3c2541c05c51",
    "runtime": "96809a1c395dac2c02c58aac39bca353dc8ef572342279cde1a078d97454d2ff",
    "objects": "0c82b5f1612d2baee71571449e0adca3f33c5931b1cc6d3ef267805f6fb9ee42",
}
PROTO = "xorgproto-2025.1.tar.xz"
TARGETS = (HERE / "packages").read_text().split()
# GCC 16 defaults to C23, which changed empty parameter lists to mean no arguments.
COMPAT = {
    "games-emulation/gngb-20060309-r2": "-g3 -fno-eliminate-unused-debug-symbols -fno-eliminate-unused-debug-types",
    "games-strategy/dopewars-1.6.2-r1": "-g3 -fno-eliminate-unused-debug-symbols -fno-eliminate-unused-debug-types",
    "games-puzzle/toppler-1.1.6-r2": "-g3 -fno-eliminate-unused-debug-symbols -fno-eliminate-unused-debug-types",
    "games-puzzle/wakkabox-1.1.0-r2": "-std=gnu17",
    "games-puzzle/amoebax-0.2.1-r2": "-std=gnu++17",
    "games-emulation/generator-0.35_p4-r1": "-std=gnu17 -Wno-error=incompatible-pointer-types",
    "games-action/moon-buggy-1.0.51-r2": "-std=gnu17",
    "games-action/xbomber-101-r1": "-std=gnu89 -Wno-error=incompatible-pointer-types",
    "games-arcade/xbubble-0.5.8-r2": "-std=gnu17",
    "games-emulation/gnuboy-1.0.3-r4": "-std=gnu17",
}
BASE_DEPS = ("app-arch/bzip2-", "sys-libs/ncurses-", "sys-libs/zlib-", "sys-devel/gettext-",
             "sys-libs/glibc-", "sys-devel/gcc-16.", "sys-devel/binutils-", "dev-util/pkgconf-")



def check(path, digest, algorithm="sha256"):
    with path.open("rb") as f:
        if hashlib.file_digest(f, algorithm).hexdigest() != digest:
            raise ValueError(f"{algorithm} mismatch for {path}")


def download(path, url, *args):
    subprocess.run(["curl", "-qfsSL", "--retry", "3", *args, url, "-o", path], check=True)


def obtain(path, url, digest, online):
    if online and not path.exists():
        tmp = path.with_suffix(".part")
        download(tmp, url)
        check(tmp, digest)
        tmp.replace(path)
    check(path, digest)
    return path


def binary(cache, dep, online):
    path = cache / dep["sha256"]
    if online and not path.exists():
        start, length = dep["offset"], dep["size"]
        compressed = path.with_suffix(".zst")
        download(compressed, RELEASE + dep["pack"], "--range", f"{start}-{start+length-1}",
                 "--max-filesize", str(length))
        if compressed.stat().st_size != length:
            raise ValueError(f"short range for {path}")
        tmp = path.with_suffix(".part")
        with tmp.open("wb") as f:
            subprocess.run(["zstd", "-dc", compressed], stdout=f, check=True)
        check(tmp, dep["sha256"])
        tmp.replace(path)
        compressed.unlink()
    check(path, dep["sha256"])
    check(path, dep["md5"], "md5")  # Cross-check packages.parquet BINPKGMD5.
    return path


def plans(cache, targets, online):
    for name, digest in INDEX.items():
        file = name + ".parquet"
        obtain(cache / file, RELEASE + file, digest, online)
    providers = {}
    for line in (HERE / "providers").read_text().splitlines():
        name, md5, digest = line.split()
        providers.setdefault(name, {})[md5] = digest
    hashes = {h for variants in providers.values() for h in variants.values()}
    objects = pq.read_table(cache / "objects.parquet", filters=[("sha256", "in", list(hashes))])
    locations = {o["sha256"]: o for o in objects.to_pylist()}
    runtime = pq.read_table(cache / "runtime.parquet", columns=["dependencies"])
    offered = {(d["cpv"], d["use"], d["sha256"]) for row in runtime.to_pylist()
               for d in row["dependencies"] if d["sha256"] in hashes}
    builds = pq.read_table(cache / "packages.parquet", filters=[("cpv", "in", targets)])
    # Bomberclone unconditionally adds -ljpeg to its SDL_image probe.
    donor = "games-emulation/generator-0.35_p4-r1"
    jpeg = "media-libs/libjpeg-turbo-3.1.4.1"
    donor_row, = pq.read_table(cache / "packages.parquet", columns=["dependencies"],
                               filters=[("cpv", "=", donor)]).to_pylist()
    result = {}
    for row in builds.to_pylist():
        cpv = row["cpv"]
        deps = {}
        installed = dict(json.loads(row["dependencies"]))
        extras = {}
        if row["cp"] == "games-action/bomberclone":
            installed[jpeg] = dict(json.loads(donor_row["dependencies"]))[jpeg]
            extras[jpeg] = donor
        for name in sorted(providers.keys() & installed.keys()):
            if name.startswith("dev-libs/glib-") and row["cp"] != "games-strategy/dopewars":
                continue
            if name == jpeg and cpv != donor and name not in extras:
                continue
            meta = installed[name]
            md5 = meta["BINPKGMD5"]
            digest = providers[name][md5]
            if (name, meta["USE"], digest) not in offered:
                raise ValueError(f"no runtime match for {cpv} {name}")
            obj = locations[digest]
            deps[name] = dict(sha256=digest, md5=md5, use=meta["USE"], pack=obj["pack"],
                              offset=obj["offset"], size=obj["stored_size"])
        base = {name: dict(md5=meta["BINPKGMD5"], use=meta["USE"])
                for name, meta in installed.items() if name.startswith(BASE_DEPS)}
        result[cpv] = dict(base=base, extras=extras, cpv=cpv, use=row["use"], package_use=row["package_use"],
                           release_flags={k: row[k] for k in ("cflags", "cxxflags", "ldflags")},
                           tree=row["tree_commit"], release_ok=row["build_ok"], objects=deps,
                           headers="x11-base/xorg-proto-2025.1" in installed)
    if set(result) != set(targets) or len(result) != len(builds):
        raise ValueError("missing or duplicate release CPV")
    return result


def prepare(cache, targets, out):
    online = out is None
    cache.mkdir(parents=True, exist_ok=True)
    sums = obtain(cache / "pilot.sums", SHARD + "SHA256SUMS", SUMS, online)
    hashes = {name: h for h, name in map(str.split, sums.read_text().splitlines())}
    pins = json.loads(obtain(cache / "provenance.json", SHARD + "provenance.json",
                             hashes["provenance.json"], online).read_text())
    tree = obtain(cache / "tree.tgz", "https://codeload.github.com/gentoo/gentoo/tar.gz/"
                  + pins["tree"], pins["tree_archive_sha256"], online)
    scripts = {}
    for name in ("configure.sh", "capture.sh", "compile.sh", "filter.py"):
        scripts[name] = obtain(cache / name, SHARD + "build/" + name, hashes["build/" + name], online)
    for name, digest in pins["bald_scripts"].items():
        path = cache / name
        if online and not path.exists():
            spec = f'{pins["bald"]}:scripts/gentoo-corpus/{name}'
            path.write_bytes(subprocess.check_output(["git", "show", spec], cwd=HERE))
        check(path, digest)
        scripts[name] = path
    release = sources.Release(cache / "cache", not online)
    recipes = plans(cache, targets, online)
    if out:
        out.mkdir()
        shutil.copy(scripts["filter.py"], out)
    dirs = {"profiles", "eclass", "licenses", "metadata/layout.conf"}
    with tempfile.TemporaryDirectory(dir=cache) as tmp:
        for cpv, plan in recipes.items():
            if plan["tree"] != pins["tree"] or pins["sources"] != sources.REV:
                raise ValueError("release mismatch")
            src = Path(tmp) / cpv
            release.stage(cpv, plan["use"], src)
            recipe = json.loads((src / "recipe.json").read_text())
            plan["archives"] = recipe["archives"]
            seed = (out or Path(tmp)) / cpv.replace("/", "__")
            shutil.copytree(src / "build", seed)
            if plan["headers"]:
                url = "https://xorg.freedesktop.org/archive/individual/proto/" + PROTO
                digest = "56898c716c0578df8a2d828c9c3e5c528277705c0484381a81960fe1a67668e8"
                shutil.copy(obtain(cache / PROTO, url, digest, online), seed)
                dirs.add("x11-base/xorg-proto")
            for name, dep in plan["objects"].items():
                dirs.add(re.split(r"-[0-9]", name, 1)[0])
                path = binary(cache, dep, online)
                dest = seed / "binpkgs" / (name + ".gpkg.tar")
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy(path, dest)
            if out:
                shutil.copytree(src / "tree", out / "tree", dirs_exist_ok=True)
                for manifest in (src / "tree").glob("*/*/Manifest"):
                    # Source index includes generated AUX/EBUILD entries. Git uses thin Manifests.
                    target = out / manifest.relative_to(src)
                    target.write_bytes(b"".join(line for line in manifest.read_bytes().splitlines(True)
                                                if line.startswith(b"DIST ")))
                for name, path in scripts.items():
                    if name != "filter.py":
                        shutil.copy(path, seed)
                if cpv in COMPAT:
                    helper = seed / "compile.sh"
                    text = helper.read_text()
                    baseline = 'debug) flags="-O0 -g -pipe"'
                    if text.count(baseline) != 1:
                        raise ValueError("unexpected pilot compile helper")
                    plan["compat"] = COMPAT[cpv]
                    if cpv.startswith("games-puzzle/amoebax-"):
                        # Leave C probes alone. Only C++ needs pre-C++20 std::accumulate.
                        text = text.replace('CXXFLAGS="%s"', 'CXXFLAGS="%s -std=gnu++17"')
                    else:
                        text = text.replace(baseline, f'debug) flags="-O0 -g -pipe {COMPAT[cpv]}"')
                    helper.write_text(text)
                (seed / "packages").write_text(cpv + "\n")
                (seed / "package.use").write_text(plan["package_use"])
                (seed / "retry.json").write_text(json.dumps(plan, indent=2, sort_keys=True) + "\n")
    if out:
        check(cache / "base.tar", pins["base_tar_sha256"])
        subprocess.run(["tar", "xzf", tree, "-C", out / "tree", "--strip-components=1",
                        *(f'gentoo-{pins["tree"]}/{d}' for d in sorted(dirs))], check=True)
    elif not (cache / "base.tar").exists():
        pack = "data/pack-00004.tar"
        path = obtain(cache / "data_pack-00004.tar", RELEASE + pack, pins["release_files"][pack], True)
        with tarfile.open(path) as archive, (cache / "base.part").open("wb") as f:
            compressed = archive.extractfile(pins["base_tar_sha256"] + ".zst")
            subprocess.run(["zstd", "-dc", "--long=27"], input=compressed.read(), stdout=f, check=True)
        check(cache / "base.part", pins["base_tar_sha256"])
        (cache / "base.part").replace(cache / "base.tar")
    else:
        check(cache / "base.tar", pins["base_tar_sha256"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("cpv", nargs="*")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--fetch", action="store_true")
    mode.add_argument("--stage", type=Path)
    args = parser.parse_args()
    targets = args.cpv or TARGETS
    if set(targets) - set(TARGETS) or len(set(targets)) != len(targets):
        parser.error("supply distinct exact GameDeps CPVs")
    prepare(args.cache, targets, args.stage)
