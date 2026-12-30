"""Fetch the public W35Puzzle inputs, or recheck and stage them entirely offline."""

import argparse
import io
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
import retry_plan as release
import sources
from check_capture import LINKER, require
from retries.GlibDeps.stage import PILOT, RELEASE, SUMS, check, obtain, unpack


TARGETS = (
    "games-arcade/gnome-robots-40.0",
    "games-board/four-in-a-row-3.38.1-r1",
    "games-board/iagno-3.38.1-r1",
    "games-puzzle/gnome-taquin-3.38.1-r1",
    "games-puzzle/gweled-0.9.1-r3",
)
GWELED = "games-puzzle/gweled-0.9.1-r3"
RSVG = "gnome-base/librsvg-2.62.4"
CYTHON = "dev-python/cython-3.3.1"
LXML = "dev-python/lxml-6.1.3"
CYTHON_URL = "https://distfiles.gentoo.org/distfiles/77/cython-3.3.1.tar.gz"
CYTHON_SHA = "e0e45989e821bef6aa9ae15c7d583ab5e055f7406c4b3624e49e06d24e90375a"
BINHOST = "https://distfiles.gentoo.org/releases/amd64/binpackages/23.0/x86-64/"
BASE = release.DIGESTS["base.tar"]


def cp(cpv):
    return re.split(r"-(?=\d)", cpv, 1)[0]


def gpkg_path(path, cpv, pin):
    """Check the package metadata before offering the file to Portage."""
    with tarfile.open(path, "r:") as archive:
        marker, meta = archive.next(), archive.next()
        prefix = marker.name.removesuffix("/gpkg-1")
        require(re.fullmatch(re.escape(cpv.split("/")[1]) + r"-\d+", prefix)
                and meta.name in (prefix + "/metadata.tar.xz", prefix + "/metadata.tar.zst"),
                f"unexpected gpkg layout for {cpv}")
        data = archive.extractfile(meta).read()
        if meta.name.endswith(".zst"):
            data = subprocess.check_output(["zstd", "-dc"], input=data)
    with tarfile.open(fileobj=io.BytesIO(data)) as metadata:
        def field(name):
            return metadata.extractfile("metadata/" + name).read().decode().strip()

        require(field("CATEGORY") + "/" + field("PF") == cpv
                and field("SLOT") == pin["SLOT"] and field("BUILD_TIME") == pin["BUILD_TIME"]
                and release.flags(field("USE")) == release.flags(pin["USE"]), f"wrong gpkg {cpv}")
    return f"{cp(cpv)}/{prefix}.gpkg.tar"


def pilot(cache, online):
    require(PILOT == RELEASE + release.PILOT + "/" and RELEASE.endswith(release.REVISION + "/"),
            "unexpected pilot")
    sums = obtain(cache / "pilot.sums", PILOT + "SHA256SUMS", SUMS, online)
    hashes = {name: h for h, name in map(str.split, sums.read_text().splitlines())}

    def get(name):
        return obtain(cache / Path(name).name, PILOT + name, hashes[name], online)

    pins = json.loads(get("provenance.json").read_bytes())
    require(pins["sources"] == sources.REV and pins["tree"] == release.TREE
            and pins["base_tar_sha256"] == BASE and pins["linker_sha256"] == LINKER,
            "unexpected pilot provenance")
    for name in ("packages.parquet", "objects.parquet"):
        require(pins["release_files"][name] == release.DIGESTS[name], f"pilot differs on {name}")
    tree = obtain(cache / "tree.tgz", "https://codeload.github.com/gentoo/gentoo/tar.gz/"
                  + release.TREE, pins["tree_archive_sha256"], online)
    scripts = [get("build/" + name) for name in ("capture.sh", "configure.sh", "compile.sh")]
    scripts.extend(check(HERE.parents[2] / name, sha) for name, sha in pins["bald_scripts"].items())
    return tree, get("build/filter.py"), scripts


def jobs(cache, targets, online):
    """Resolve binaries by target snapshot. Never pick a package by CPV alone."""
    for name in ("packages.parquet", "runtime.parquet", "objects.parquet"):
        obtain(cache / name, RELEASE + name, release.DIGESTS[name], online)

    def rows(name):
        table = pq.read_table(cache / (name + ".parquet"), filters=[("cpv", "in", TARGETS)])
        result = {r["cpv"]: r for r in table.to_pylist()}
        require(len(table) == len(result) == len(TARGETS), f"missing or duplicate {name} row")
        return result

    packages, runtime = rows("packages"), rows("runtime")
    build_tools = {}
    for line in (HERE / "binhost.lock").read_text().splitlines():
        name, sha, path = line.split()
        require(name not in build_tools and path.startswith(cp(name) + "/"), name)
        build_tools[name] = dict(sha256=sha, url=BINHOST + path)

    snapshots = {}
    result = {}
    for cpv in targets:
        row, run = packages[cpv], runtime[cpv]
        require(row["build_ok"] and row["tree_commit"] == release.TREE
                and not row["restrict"] and run["base_sha256"] == BASE
                and not run["equal_use_substitutions"], f"unexpected release job {cpv}")
        installed = json.loads(row["dependencies"])
        snapshot = snapshots[cpv] = dict(installed)
        require(len(snapshot) == len(installed) and cpv in snapshot
                and release.flags(snapshot[cpv]["USE"]) == release.flags(row["use"]),
                f"bad snapshot for {cpv}")
        binaries = {n: dict(t, **snapshot[n]) for n, t in build_tools.items() if n in snapshot}
        # The two games which don't use librsvg at runtime still require its Vala API.
        needed = {d["cpv"]: d for d in run["dependencies"]}
        require(len(needed) == len(run["dependencies"]), f"duplicate runtime dependency for {cpv}")
        if RSVG not in needed:
            donor = runtime[TARGETS[0]]
            needed[RSVG], = [d for d in donor["dependencies"] if d["cpv"] == RSVG]
        for name, dep in needed.items():
            meta = snapshot[name]
            require(release.flags(meta["USE"]) == release.flags(dep["use"]), f"wrong USE {name}")
            binaries[name] = dict(meta, sha256=dep["sha256"])
        helpers = {} if cpv == GWELED else {k: snapshot[k] for k in (CYTHON, LXML)}
        output, = run["outputs"]
        result[cpv] = dict(cpv=cpv, use=row["use"], package_use=row["package_use"], base_sha256=BASE,
                           output=output["path"], binaries=binaries, helpers=helpers,
                           revision=release.REVISION, pilot=release.PILOT, tree=release.TREE)

    hashes = {b["sha256"] for j in result.values() for b in j["binaries"].values()} | {BASE}
    table = pq.read_table(cache / "objects.parquet", filters=[("sha256", "in", list(hashes))])
    objects = {o["sha256"]: o for o in table.to_pylist()}
    base = release.installed(unpack(cache / "base.tar", objects[BASE], online))
    for cpv, plan in result.items():
        snapshot = snapshots[cpv]
        plan["base"] = {item[0]: snapshot[item[0]] for item in base}
        require({release.identity(n, row) for n, row in plan["base"].items()} == base,
                f"base differs from {cpv} snapshot")
        for name, b in plan["binaries"].items():
            sha = b["sha256"]
            if sha in objects:
                b.pop("url", None)
                b.update({k: objects[sha][k] for k in ("pack", "offset", "stored_size")})
                unpack(cache / sha, dict(b, md5=b["BINPKGMD5"]), online)
            else:
                check(obtain(cache / sha, b["url"], sha, online), b["BINPKGMD5"], "md5")
            b["gpkg"] = gpkg_path(cache / sha, name, b)
    return result


def prepare(cache, targets, out):
    online = out is None
    require(online or not out.exists(), f"output already exists: {out}")
    cache.mkdir(parents=True, exist_ok=True)
    tree, filter_script, scripts = pilot(cache, online)
    plans = jobs(cache, targets, online)
    source = sources.Release(cache / "sources", not online)
    with tempfile.TemporaryDirectory(dir=cache) as tmp:
        recipes = {}
        requested = {c: p["use"] for c, p in plans.items()}
        helpers = [p["helpers"] for p in plans.values() if p["helpers"]]
        if helpers:
            require(all(h == helpers[0] for h in helpers), "conflicting helper variants")
            requested[LXML] = helpers[0][LXML]["USE"]
            cython = obtain(cache / "cython-3.3.1.tar.gz", CYTHON_URL, CYTHON_SHA, online)
        for cpv, use in requested.items():
            src = Path(tmp) / cpv
            source.stage(cpv, use, src)
            recipes[cpv] = json.loads((src / "recipe.json").read_bytes())
            print(cpv, "verified", *(a["file"] for a in recipes[cpv]["archives"]), flush=True)
        if online:
            return

        out.mkdir()
        shutil.copyfile(filter_script, out / "filter.py")
        dirs = {"profiles", "eclass", "licenses", "metadata/layout.conf"}
        for cpv, plan in plans.items():
            dirs.update(map(cp, [cpv, *plan["binaries"], *plan["helpers"]]))
        repo = out / "tree"
        repo.mkdir()
        subprocess.run(["tar", "xzf", tree, "-C", repo, "--strip-components=1",
                        *(f"gentoo-{release.TREE}/{d}" for d in sorted(dirs))], check=True)
        for cpv, recipe in recipes.items():
            for name, digest in recipe["files"].items():
                if Path(name).name == "Manifest":
                    # Source release adds non-DIST entries. Portage uses Git's thin Manifest.
                    manifest = (Path(tmp) / cpv / "tree" / name).read_bytes()
                    dist = [line for line in manifest.splitlines() if line.startswith(b"DIST ")]
                    require(dist == (repo / name).read_bytes().splitlines(), f"wrong Manifest {cpv}")
                else:
                    check(repo / name, digest)

        if helpers:
            lines = (repo / "dev-python/cython/Manifest").read_text().splitlines()
            fields, = [line.split() for line in lines if line.startswith(f"DIST {cython.name} ")]
            check(cython, fields[fields.index("SHA512") + 1], "sha512")
            bootstrap = out / "bootstrap"
            shutil.copytree(Path(tmp) / LXML / "build", bootstrap)
            shutil.copyfile(cython, bootstrap / "distfiles" / cython.name)
            (bootstrap / "helpers.json").write_text(json.dumps(helpers[0], indent=2))
            scripts_for_bootstrap = {"configure.sh", "ld-capture.py"}
            for f in scripts:
                if f.name in scripts_for_bootstrap:
                    shutil.copyfile(f, bootstrap / f.name)
        for cpv, plan in plans.items():
            seed = out / "seeds" / cpv.replace("/", "__")
            shutil.copytree(Path(tmp) / cpv / "build", seed)
            for f in scripts:
                shutil.copyfile(f, seed / f.name)
            (seed / "packages").write_text(cpv + "\n")
            (seed / "package.use").write_text(plan["package_use"])
            if plan["helpers"]:
                plan["helper_sources"] = {
                    LXML: recipes[LXML]["archives"][0],
                    CYTHON: dict(file=cython.name, url=CYTHON_URL, sha256=CYTHON_SHA),
                }
            (seed / "dependencies").write_text("".join(n + "\n" for n in sorted(plan["binaries"])))
            for dep in plan["binaries"].values():
                dest = seed / "binpkgs" / dep["gpkg"]
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(cache / dep["sha256"], dest)
            plan["recipe"] = recipes[cpv]
            (seed / "retry.json").write_text(json.dumps(plan, sort_keys=True, indent=2) + "\n")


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
        parser.error("supply distinct exact W35Puzzle CPVs")
    prepare(args.cache, targets, args.stage)
