"""Stage the five W35 editor retries from verified public indexes. See README.md."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
sys.path.insert(0, str(HERE.parent))
import retry_plan as release
from GlibDeps import stage as fetch

TARGETS = (
    "app-editors/gedit-49.0-r1",
    "app-editors/gedit-plugins-49.0-r1",
    "app-editors/gnome-text-editor-50.1",
    "app-editors/pluma-plugins-1.28.0-r1",
    "app-text/gtranslator-51.0",
)
PLUMA = "app-editors/pluma-1.28.1"
CYTHON = "dev-python/cython-3.3.1"
LXML = "dev-python/lxml-6.1.3"
BINHOST = "https://distfiles.gentoo.org/releases/amd64/binpackages/23.0/x86-64/"
SOURCES = ("https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/resolve/"
           + release.SOURCES + "/")
# Libraries used during compilation but missing from some runtime subsets.
DONORS = {
    "dev-libs/gobject-introspection-1.86.0-r1": "app-arch/file-roller-44.7",
    "dev-libs/icu-78.3": TARGETS[0],
    "media-libs/libjpeg-turbo-3.1.4.1": TARGETS[2],
    "x11-libs/libICE-1.1.2": PLUMA,
    "x11-libs/libSM-1.2.6": PLUMA,
    "x11-libs/vte-0.84.1": "x11-terms/gnome-terminal-3.58.0",
}


def binhost():
    pins = {}
    for line in (HERE / "binhost.sha256").read_text().splitlines():
        digest, path = line.split()
        category, _, filename = path.split("/")
        cpv = category + "/" + filename.rsplit("-", 1)[0]
        if cpv in pins:
            raise ValueError(f"duplicate binhost pin for {cpv}")
        pins[cpv] = dict(sha256=digest, url=BINHOST + path)
    return pins


def select(cpv, packages, runtime, extras):
    job, run = packages[cpv], runtime[cpv]
    if (not job["build_ok"] or job["tree_commit"] != release.TREE
            or job["restrict"] or not job["license"]):
        raise ValueError(f"unexpected release row for {cpv}")
    installed = dict(json.loads(job["dependencies"]))
    del installed[cpv]
    objects = {}

    def add(name, owner):
        row = runtime[owner]
        if (row["base_sha256"] != release.DIGESTS["base.tar"]
                or name in row["equal_use_substitutions"]):
            raise ValueError(f"unexpected base or substitution for {name}")
        dep, = (d for d in row["dependencies"] if d["cpv"] == name)
        source = dict(json.loads(packages[owner]["dependencies"]))[name]
        if (release.identity(name, installed[name]) != release.identity(name, source)
                or release.flags(dep["use"]) != release.flags(source["USE"])):
            raise ValueError(f"different dependency variant for {name}")
        objects[name] = dict(sha256=dep["sha256"], runtime=owner)

    for d in run["dependencies"]:
        add(d["cpv"], cpv)
    for name, owner in DONORS.items():
        if name in installed and name not in objects:
            add(name, owner)
    for name, pin in extras.items():
        if name in installed:
            if name in objects:
                raise ValueError(f"ambiguous pin for {name}")
            objects[name] = pin
    return dict(cpv=cpv, use=job["use"], package_use=job["package_use"],
                license=job["license"], installed=installed, binaries=objects,
                outputs=sorted(Path(o["path"]).name for o in run["outputs"]))


def indexed(db, table, keys, column="cpv"):
    rows = db.execute(f'SELECT * FROM {table} WHERE "{column}" IN ?', [list(keys)])
    names = [x[0] for x in rows.description]
    return [dict(zip(names, row)) for row in rows.fetchall()]


def by_key(rows, key):
    result = {row[key]: row for row in rows}
    if len(result) != len(rows):
        raise ValueError(f"ambiguous {key} in release")
    return result


def recipes(db, packages, jobs):
    wanted = {*TARGETS, PLUMA, LXML}
    configs = indexed(db, "configurations", wanted)
    archives = {(r["cpv"], r["file"]): r for r in indexed(db, "sources", wanted)}
    selected = {}
    for name in sorted(wanted):
        use = packages[name]["use"]
        if name in (PLUMA, LXML):
            for job in jobs.values():
                if (name in job["installed"] and
                        release.flags(job["installed"][name]["USE"]) != release.flags(use)):
                    raise ValueError(f"different source variant for {name}")
        config, = (c for c in configs if c["cpv"] == name
                   and release.flags(c["use"]) == release.flags(use))
        files = [archives[name, path] for path in config["files"]]
        if not files or config["base_recipe"]:
            raise ValueError(f"missing source for {name}")
        selected[name] = dict(ebuild=config["ebuild"].removeprefix("gentoo/"),
                              sha256=config["ebuild_sha256"], files=files)
    return selected


def reference_links(db, jobs):
    # Release full builds used LLD. Match every package-owned input by
    # resolved path and digest while allowing additional BFD dependencies.
    for job in jobs.values():
        job["links"] = {}
    rows = db.execute("""
        SELECT cpv, output, role, inputs FROM invocations
        WHERE cpv IN ? AND origin = 'full-build' AND exit = 0
          AND role <> 'configure-probe'
    """, [list(jobs)])
    for cpv, output, role, inputs in rows.fetchall():
        job = jobs[cpv]
        links = job["links"]
        name = Path(output).name
        system = {}
        for item in inputs:
            if not item["owner"]:
                continue
            path = item["real_path"] or os.path.normpath(item["path"])
            if (item["owner"] not in job["installed"] or not path.startswith("/")
                    or system.setdefault(path, item["sha256"]) != item["sha256"]):
                raise ValueError(f"invalid release input for {cpv}: {path}")
        if name in links or not system:
            raise ValueError(f"unexpected release link for {cpv}: {name}")
        links[name] = dict(role=role, output=output, system=system)
    for job in jobs.values():
        shipped = sorted(k for k, row in job["links"].items() if row["role"] == "shipped")
        if shipped != job["outputs"]:
            raise ValueError("release link and runtime outputs disagree")


def plan(cache, online):
    import duckdb

    if (not fetch.RELEASE.endswith("/" + release.REVISION + "/")
            or fetch.PILOT != fetch.RELEASE + release.PILOT + "/"
            or fetch.SUMS != "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"):
        raise ValueError("wrong pilot transport")
    with duckdb.connect(config={"threads": 2}) as db:
        for name in ("packages", "runtime", "objects", "invocations", "configurations", "sources"):
            root = SOURCES if name in ("configurations", "sources") else fetch.RELEASE
            f = name + ".parquet"
            path = fetch.obtain(cache / f, root + f, release.DIGESTS[f], online)
            db.read_parquet(str(path)).create_view(name)
        keys = {*TARGETS, *DONORS.values(), LXML}
        packages = by_key(indexed(db, "packages", keys), "cpv")
        runtime = by_key(indexed(db, "runtime", keys), "cpv")
        pins = binhost()
        jobs = {c: select(c, packages, runtime, pins) for c in TARGETS}
        reference_links(db, jobs)
        sources = recipes(db, packages, jobs)
        binary = {}
        for name, job in jobs.items():
            job["archives"] = {Path(f["file"]).name: f["sha256"] for f in sources[name]["files"]}
            for dep, item in job["binaries"].items():
                row = job["installed"][dep]
                key = item["sha256"]
                data = {**item, "md5": row["BINPKGMD5"]}
                if binary.setdefault(key, data)["md5"] != data["md5"]:
                    raise ValueError(f"binary identity conflict for {dep}")
        ids = {k for k, v in binary.items() if "runtime" in v}
        ids.add(release.DIGESTS["base.tar"])
        ranges = by_key(indexed(db, "objects", ids, "sha256"), "sha256")
    return jobs, sources, binary, ranges


def inputs(cache, online):
    cache.mkdir(parents=True, exist_ok=True)
    jobs, sources, binary, ranges = plan(cache, online)

    def pilot(name, digest):
        return fetch.obtain(cache / ("pilot-" + Path(name).name), fetch.PILOT + name, digest, online)

    sums = pilot("SHA256SUMS", fetch.SUMS)
    hashes = {name: h for h, name in map(str.split, sums.read_text().splitlines())}
    pins = json.loads(pilot("provenance.json", hashes["provenance.json"]).read_bytes())
    if (pins["tree"] != release.TREE or pins["sources"] != release.SOURCES
            or pins["base_tar_sha256"] != release.DIGESTS["base.tar"]):
        raise ValueError("pilot pin mismatch")
    helpers = {name: pilot("build/" + name, hashes["build/" + name])
               for name in ("configure.sh", "compile.sh")}
    for name, digest in pins["bald_scripts"].items():
        helpers[name] = fetch.check(HERE.parents[2] / name, digest)
    fetch.obtain(cache / "tree.tgz", "https://codeload.github.com/gentoo/gentoo/tar.gz/"
                 + release.TREE, pins["tree_archive_sha256"], online)
    base = fetch.unpack(cache / "base.tar", ranges[pins["base_tar_sha256"]], online)
    installed = release.installed(base)
    for job in jobs.values():
        for row in installed:
            if release.identity(row[0], job["installed"][row[0]]) != row:
                raise ValueError(f"wrong base variant for {row[0]}")
        job["base"] = sorted(row[0] for row in installed)

    def obtain_binary(digest):
        obj = binary[digest]
        path = cache / digest
        if "url" in obj:
            fetch.obtain(path, obj["url"], digest, online)
        else:
            fetch.unpack(path, ranges[digest], online)
        fetch.check(path, obj["md5"], "md5")

    with ThreadPoolExecutor(max_workers=4) as pool:
        list(pool.map(obtain_binary, binary))
    # Gentoo's Cython is permissively licensed and absent from the source index.
    fetch.obtain(cache / "cython-3.3.1.tar.gz",
                 "https://distfiles.gentoo.org/distfiles/77/cython-3.3.1.tar.gz",
                 "e0e45989e821bef6aa9ae15c7d583ab5e055f7406c4b3624e49e06d24e90375a", online)
    for source in sources.values():
        for row in source["files"]:
            path = cache / Path(row["file"]).name
            fetch.obtain(path, SOURCES + row["file"], row["sha256"], online)
            if path.stat().st_size != row["size"]:
                raise ValueError(f"wrong source size for {path.name}")
    return jobs, sources, helpers


def stage(cache, out, jobs, sources, helpers):
    out.mkdir()
    seed = out / "seed"
    (seed / "distfiles").mkdir(parents=True)
    for name, path in helpers.items():
        shutil.copyfile(path, seed / name)
    # Restrict the archive hook to the target and require repeated A observations to agree.
    subprocess.run([sys.executable, "-B", HERE.parents[1] / "capture_archives.py",
                    "--out", seed / "capture.sh"], check=True)
    for name in ("cython-3.3.1.tar.gz", "lxml-6.1.3.gh.tar.gz"):
        shutil.copyfile(cache / name, seed / "distfiles" / name)
    common = set.intersection(*(set(j["binaries"]) for j in jobs.values()))
    for dep in common:
        if (len({j["binaries"][dep]["sha256"] for j in jobs.values()}) != 1
                or len({release.identity(dep, j["installed"][dep]) for j in jobs.values()}) != 1):
            raise ValueError(f"conflicting shared variants for {dep}")

    def stage_packages(dest, job, names):
        for name in sorted(names):
            package = dest / "binpkgs" / (name + ".gpkg.tar")
            package.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(cache / job["binaries"][name]["sha256"], package)

    stage_packages(seed, jobs[TARGETS[0]], common)
    paths = {"profiles", "eclass", "licenses", "metadata/layout.conf"}
    packages = {CYTHON, *sources}
    for cpv, job in jobs.items():
        packages.update(job["binaries"])
        dest = out / cpv.replace("/", "__")
        (dest / "distfiles").mkdir(parents=True)
        stage_packages(dest, job, job["binaries"].keys() - common)
        (dest / "packages").write_text(cpv + "\n")
        (dest / "package.use").write_text(job["package_use"])
        for name in job["archives"]:
            shutil.copyfile(cache / name, dest / "distfiles" / name)
        (dest / "sources.sha256").write_text("".join(
            f"{sha}  {name}\n" for name, sha in job["archives"].items()))
        if cpv == TARGETS[3]:
            shutil.copyfile(cache / "pluma-1.28.1.tar.xz", dest / "pluma-1.28.1.tar.xz")
        (dest / "plan.json").write_text(json.dumps(job, sort_keys=True, indent=2) + "\n")
    paths.update(re.split(r"-[0-9]", cpv, 1)[0] for cpv in packages)
    shutil.copyfile(cache / "tree.tgz", seed / "tree.tgz")
    (seed / "tree.list").write_text("".join(f"gentoo-{release.TREE}/{p}\n" for p in sorted(paths)))
    (seed / "ebuilds.sha256").write_text(
        "77797804327f44666a02c83cf1acc4d21d89d918a9b08bf26477c152fc111b3b  "
        "dev-python/cython/cython-3.3.1.ebuild\n" +
        "".join(f"{s['sha256']}  {s['ebuild']}\n" for s in sources.values()))
    (out / "targets").write_text("".join(name + "\n" for name in jobs))
    print(f"{len(common)} shared packages")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--fetch", action="store_true")
    mode.add_argument("--stage", type=Path)
    args = parser.parse_args()
    jobs, sources, helpers = inputs(args.cache, args.fetch)
    if args.stage:
        stage(args.cache, args.stage, jobs, sources, helpers)
    for cpv, job in jobs.items():
        print(cpv, len(job["binaries"]), "binaries,", *job["archives"])


if __name__ == "__main__":
    main()
