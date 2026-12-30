"""Fetch public W35Music inputs, or verify and stage a private offline run."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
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
import retry_plan as release
import sources
from retries.Audio.retry import ROOT, check, download, obtain

URL = ROOT + release.REVISION + "/"
PILOT = URL + release.PILOT + "/"
SUMS = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"
GENTOO = "https://distfiles.gentoo.org/releases/amd64/binpackages/23.0/x86-64/"
GRIP = "media-sound/grip-4.2.4-r1"
LXMUSIC = "media-sound/lxmusic-0.4.7-r2"
QSAMPLER = "media-sound/qsampler-1.0.0-r1"
RIPPERX = "media-sound/ripperx-3.0.2"
SEQ24 = "media-sound/seq24-0.9.3-r1"
TARGETS = (GRIP, LXMUSIC, QSAMPLER, RIPPERX, SEQ24)
GTK3 = "x11-libs/gtk+-3.24.52"
XMMS = "media-sound/xmms2-0.9.7"
REBUILD = {LXMUSIC: XMMS, QSAMPLER: "dev-qt/qttools-6.11.3"}

# Extra build requirements missing from the target's runtime list. Verify the
# GPKG itself against the receiving build, even when taken from another row.
EXTRA = {
    GRIP: {"media-libs/id3lib-3.8.3-r12": "media-sound/id3v2-0.1.12-r1",
           "media-sound/lame-3.100-r3": QSAMPLER},
    LXMUSIC: {GTK3: "app-accessibility/caribou-0.4.21-r9",
              "x11-libs/libnotify-0.8.8": "app-cdr/brasero-3.12.4",
              "media-libs/libglvnd-1.7.0": QSAMPLER},
    QSAMPLER: {"dev-qt/qtsvg-6.11.3": "app-misc/francis-26.08.3",
               "media-libs/alsa-lib-1.2.16.1": SEQ24},
}
# The corpus omits some build tools and publishes different *target*
# binaries for others. Pin the matching official GPKGs, never a rolling index.
COMMON = {
    "x11-base/xorg-proto-2025.1": (3, "ec35c16b504606f83065e1c8d212a625e20f9356e1bd68db206f64037e2f6926"),
    "dev-util/glib-utils-2.88.4": (1, "b708b35e156a44578e1b4fbb443daa45115324fad5731c8ee52a38b8d2fb0853"),
}
GTK = {
    "x11-misc/shared-mime-info-2.5.1": (2, "25b28548ec18965cc8d4eddce4afd9e07c95884e4ab8c8badc46c90776256c61"),
    "dev-util/gtk-update-icon-cache-3.24.42": (7, "557263806938705c066f430072b35dd4e6695853a5ed264f21ec93e9a3c2a1ee"),
}
INTL = {
    "dev-perl/XML-Parser-2.470.0-r1": (6, "b46be614f8a347fba3ae3e31d069fe039fc9416cdfc15074188b4daffeb605ba"),
    "dev-util/intltool-0.51.0-r3": (1, "17a6da5a93ef69ebf6f2d3d711a3717d4144981ea3dea9e190159d66433ac392"),
}


def targets(parser, requested):
    if set(requested) - set(TARGETS) or len(set(requested)) != len(requested):
        parser.error("expected distinct exact W35Music CPVs")
    return requested or TARGETS


def package(cpv):
    return re.split(r"-[0-9]", cpv, 1)[0]


def provider(snapshot, item):
    name = item["cpv"]
    meta = snapshot[name]
    if not meta["BINPKGMD5"] or set(item["use"].split()) != set(meta["USE"].split()):
        raise ValueError(f"wrong variant for {name}")
    return {**meta, "sha256": item["sha256"]}


def plan(cpv, builds, runtimes):
    build = builds[cpv]
    if (build["tree_commit"] != release.TREE or build["deps_exit"] != 0
            or (not build["build_ok"] and cpv != LXMUSIC)):
        raise ValueError(f"wrong release build for {cpv}")
    dependencies = json.loads(build["dependencies"])
    snapshot = dict(dependencies)
    if len(snapshot) != len(dependencies):
        raise ValueError("duplicate installed CPV")
    binaries = {}

    def add(row, only=None):
        runtime = runtimes[row]
        if runtime["base_sha256"] != release.DIGESTS["base.tar"]:
            raise ValueError("different base")
        for d in runtime["dependencies"]:
            name = d["cpv"]
            if only and name != only:
                continue
            if name in runtime["equal_use_substitutions"]:
                raise ValueError(f"declared substitution for {name}")
            pin = provider(snapshot, d)
            if name in binaries:
                if row == XMMS and binaries[name]["sha256"] == pin["sha256"]:
                    continue
                raise ValueError(f"duplicate or conflicting binary for {name}")
            binaries[name] = dict(pin, runtime=row)
        if only and only not in binaries:
            raise ValueError(f"missing {only}")

    if cpv == LXMUSIC:
        # No release runtime row. Use its own installed snapshot for both
        # the GTK3 and XMMS2 libraries, sharing just GLib between the lists.
        add(GTK3)
        add(XMMS)
        outputs = ["lxmusic"]
    else:
        add(cpv)
        outputs = sorted(Path(o["path"]).name for o in runtimes[cpv]["outputs"])
    for name, row in EXTRA.get(cpv, {}).items():
        add(row, name)
    # LXMusic's ebuild omitted the intltool requirement of its configure.
    snapshots = {cpv: snapshot}
    if cpv == LXMUSIC:
        snapshots[GRIP] = dict(json.loads(builds[GRIP]["dependencies"]))
    for name, (number, digest) in (COMMON if cpv == QSAMPLER else COMMON | GTK | INTL).items():
        if name in binaries:
            raise ValueError(f"duplicate build tool: {name}")
        origin = GRIP if cpv == LXMUSIC and name in INTL else cpv
        meta = snapshots[origin][name]
        file = f"{package(name)}/{name.split('/')[1]}-{number}.gpkg.tar"
        binaries[name] = dict(meta, sha256=digest, url=GENTOO + file, snapshot=origin)
    rebuild = {REBUILD[cpv]: snapshot[REBUILD[cpv]]} if cpv in REBUILD else {}
    return dict(cpv=cpv, use=build["use"], package_use=build["package_use"], outputs=outputs,
                binaries=binaries, rebuild=rebuild, revision=release.REVISION,
                pilot=release.PILOT, base=release.DIGESTS["base.tar"], tree=release.TREE)


def packed(cache, obj, online, name=None):
    path = cache / (name or obj["sha256"])
    if online and not path.exists():
        start, length = obj["offset"], obj["stored_size"]
        with tempfile.TemporaryDirectory(dir=cache) as tmp:
            blob, data = Path(tmp) / "blob", Path(tmp) / "raw"
            download(blob, URL + obj["pack"], "--range", f"{start}-{start+length-1}",
                     "--max-filesize", str(length))
            if blob.stat().st_size != length:
                raise ValueError("short pack range")
            with data.open("wb") as dst:
                subprocess.run(["zstd", "-dc", "--long=27", blob], stdout=dst, check=True)
            check(data, obj["sha256"])
            data.replace(path)
    if path.stat().st_size != obj["size"]:
        raise ValueError(f"size mismatch for {path}")
    check(path, obj["sha256"])
    return path


def prepare(cache, targets, out=None):
    online = out is None
    if online:
        cache.mkdir(exist_ok=True, parents=True)
    else:
        out.mkdir()
    sums = obtain(cache / "SHA256SUMS", PILOT + "SHA256SUMS", SUMS, online)
    hashes = {n: h for h, n in map(str.split, sums.read_text().splitlines())}

    def helper(file):
        return obtain(cache / Path(file).name, PILOT + file, hashes[file], online)

    pins = json.loads(helper("provenance.json").read_bytes())
    if (pins["sources"] != sources.REV or pins["tree"] != release.TREE
            or pins["base_tar_sha256"] != release.DIGESTS["base.tar"]):
        raise ValueError("unexpected pilot pins")
    scripts = [helper("build/" + s) for s in ("configure.sh", "compile.sh", "capture.sh")]
    for name, digest in pins["bald_scripts"].items():
        path = DEBUG.parent / name
        check(path, digest)
        scripts.append(path)

    def rows(name, key, keys):
        file = name + ".parquet"
        path = obtain(cache / file, URL + file, release.DIGESTS[file], online)
        data = pq.read_table(path, filters=[(key, "in", sorted(keys))]).to_pylist()
        by_key = {r[key]: r for r in data}
        if len(by_key) != len(data) or by_key.keys() != keys:
            raise ValueError(f"missing or repeated {name} rows")
        return by_key

    builds = rows("packages", "cpv", set(targets) | ({GRIP} if LXMUSIC in targets else set()))
    needed = set(targets) - {LXMUSIC}
    if LXMUSIC in targets:
        needed.update((GTK3, XMMS))
    for cpv in targets:
        needed.update(EXTRA.get(cpv, {}).values())
    runtimes = rows("runtime", "cpv", needed)
    plans = {cpv: plan(cpv, builds, runtimes) for cpv in targets}
    unique = {v["sha256"]: v for p in plans.values() for v in p["binaries"].values()}
    ids = {sha for sha, v in unique.items() if "runtime" in v}
    objects = rows("objects", "sha256", ids | {pins["base_tar_sha256"]})

    def get_binary(item):
        digest, dep = item
        if "url" in dep:
            path = obtain(cache / Path(dep["url"]).name, dep["url"], digest, online)
        else:
            path = packed(cache, objects[digest], online)
        return digest, path

    with ThreadPoolExecutor(4) as pool:
        binaries = dict(pool.map(get_binary, unique.items()))
    packed(cache, objects[pins["base_tar_sha256"]], online, "base.tar")
    tree = obtain(cache / "tree.tgz", "https://codeload.github.com/gentoo/gentoo/tar.gz/"
                  + pins["tree"], pins["tree_archive_sha256"], online)
    source = sources.Release(cache, offline=not online)
    if out:
        directories = tuple({package(n) + "/" for cpv, p in plans.items()
                             for n in [cpv, *p["binaries"], *p["rebuild"]]})
        with tarfile.open(tree, "r|gz") as src:
            for member in src:
                member.name = member.name.partition("/")[2]
                if member.name.startswith(("profiles/", "eclass/", "licenses/",
                                           "metadata/layout.conf") + directories):
                    src.extract(member, out / "tree", filter="data")
    for cpv, p in plans.items():
        rebuild = ", ".join(p["rebuild"]) or "none"
        print(cpv, len(p["binaries"]), "GPKGs, rebuild", rebuild, flush=True)
        with tempfile.TemporaryDirectory(dir=out or cache) as tmp:
            seed = Path(tmp) if online else out / cpv.replace("/", "__")
            for name, use in [(cpv, p["use"]), *((n, m["USE"]) for n, m in p["rebuild"].items())]:
                dest = Path(tmp) / name
                source.stage(name, use, dest)
                recipe = json.loads((dest / "recipe.json").read_bytes())
                if name == cpv:
                    p["recipe"] = recipe
                else:
                    p["rebuild"][name]["recipe"] = recipe
                if out:
                    for file, digest in recipe["files"].items():
                        path = out / "tree" / file
                        if file.endswith("/Manifest"):
                            lines = (dest / "tree" / file).read_bytes().splitlines(True)
                            if path.read_bytes() != b"".join(l for l in lines if l.startswith(b"DIST ")):
                                raise ValueError(f"thin Manifest mismatch for {name}")
                        else:
                            check(path, digest)
                    shutil.copytree(dest / "build", seed, dirs_exist_ok=True)
            for name, dep in p["binaries"].items():
                path = binaries[dep["sha256"]]
                check(path, dep["BINPKGMD5"], "md5")
                if out:
                    dst = seed / "binpkgs" / (name + ".gpkg.tar")
                    dst.parent.mkdir(exist_ok=True, parents=True)
                    shutil.copy(path, dst)
            if out:
                for script in [*scripts, HERE / "guest.sh"]:
                    shutil.copy(script, seed)
                (seed / "packages").write_text(cpv + "\n")
                (seed / "package.use").write_text(p["package_use"])
                (seed / "plan.json").write_text(json.dumps(p, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("cpv", nargs="*")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--fetch", action="store_true")
    mode.add_argument("--stage", type=Path)
    args = parser.parse_args()
    os.umask(0o077)
    prepare(args.cache.resolve(), targets(parser, args.cpv), args.stage)
