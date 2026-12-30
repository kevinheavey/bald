"""Fetch pinned public inputs or stage five offline GTK+ 3 compile retries."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
DEBUG = HERE.parents[1]
sys.path.insert(0, str(DEBUG))
import retry_plan as release
from check_capture import LDFLAGS, require

PINS = json.loads((HERE / "pins.json").read_bytes())
TARGETS = PINS["targets"]
URL = f"https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/{release.REVISION}/"
PILOT = URL + release.PILOT + "/"
PILOT_SUMS = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"
XORG = "https://xorg.freedesktop.org/archive/individual/proto/xorgproto-2025.1.tar.xz"
# These installed build dependencies do not appear in the five runtime rows.
DONORS = {
    "dev-libs/gobject-introspection-1.86.0-r1": "app-arch/file-roller-44.7",
    "media-libs/libglvnd-1.7.0": "app-accessibility/kontrast-26.08.3",
}
GLIB = "dev-libs/glib-2.88.4-r1"
MIME = "x11-misc/shared-mime-info-2.5.1"


def check(path, digest, algorithm="sha256"):
    with path.open("rb") as stream:
        require(hashlib.file_digest(stream, algorithm).hexdigest() == digest,
                f"{algorithm} mismatch: {path}")
    return path


def fetch(path, url, sha, online, obj=None):
    """Object offsets address zstd payloads, SHA-256 identifies decompressed bytes."""
    if not online or path.exists():
        return check(path, sha)
    with tempfile.TemporaryDirectory(dir=path.parent) as tmp:
        part = Path(tmp) / "part"
        curl = ["curl", "-qfsSL", "--proto", "=https", "--retry", "3"]
        if obj:
            start, size = obj["offset"], obj["stored_size"]
            blob = Path(tmp) / "blob.zst"
            subprocess.run([*curl, "--range", f"{start}-{start + size - 1}",
                            "--max-filesize", str(size), url, "-o", blob], check=True)
            require(blob.stat().st_size == size, "short pack range")
            with part.open("wb") as stream:
                subprocess.run(["zstd", "-dc", "--long=27", blob], stdout=stream, check=True)
            require(part.stat().st_size == obj["size"], "wrong object size")
        else:
            subprocess.run([*curl, url, "-o", part], check=True)
        check(part, sha).replace(path)
    return path


def join(packages, runtime):
    """Bind each exact binary to the target's installed snapshot, including USE."""
    snapshots = {cpv: dict(json.loads(p["dependencies"])) for cpv, p in packages.items()}
    binaries, jobs = {}, {}
    for cpv, target in TARGETS.items():
        p = packages[cpv]
        require(p["build_ok"] and p["deps_exit"] == 0 and p["tree_commit"] == release.TREE
                and p["use"] == target["use"] and p["ldflags"] == LDFLAGS, cpv)
        require([Path(o["path"]).name for o in runtime[cpv]["outputs"]] == [target["output"]],
                f"wrong shipped output: {cpv}")
        require(PINS["support"].keys() <= snapshots[cpv].keys(), f"missing support: {cpv}")
        deps = {d["cpv"]: cpv for d in runtime[cpv]["dependencies"]}
        deps.update(DONORS)
        for name, source in deps.items():
            row = runtime[source]
            require(row["base_sha256"] == release.DIGESTS["base.tar"]
                    and name not in row["equal_use_substitutions"], f"wrong runtime: {source}")
            item, = [d for d in row["dependencies"] if d["cpv"] == name]
            installed = snapshots[cpv][name]
            require(installed == snapshots[source][name] and installed["USE"] == item["use"],
                    f"wrong variant: {name}")
            require(PINS["binaries"][name] == item["sha256"]
                    and binaries.setdefault(name, installed) == installed, f"wrong binary: {name}")
        jobs[cpv] = dict(dependencies={name: binaries[name] for name in sorted(deps)},
                         package_use=p["package_use"])
    require(binaries.keys() == PINS["binaries"].keys(), "unused binary pin")
    return jobs, binaries


def indexes(cache, online):
    import pyarrow.parquet as pq

    def rows(name, column, keys):
        filename = name + ".parquet"
        path = fetch(cache / filename, URL + filename, release.DIGESTS[filename], online)
        data = pq.read_table(path, filters=[(column, "in", list(keys))]).to_pylist()
        require(sorted(r[column] for r in data) == sorted(keys), f"missing or duplicate {name}")
        return {r[column]: r for r in data}

    cpvs = set(TARGETS) | set(DONORS.values())
    jobs, binaries = join(rows("packages", "cpv", cpvs), rows("runtime", "cpv", cpvs))
    base = release.DIGESTS["base.tar"]
    objects = rows("objects", "sha256", [base, *PINS["binaries"].values()])

    def unpack(sha, name):
        obj = objects[sha]
        return fetch(cache / name, URL + obj["pack"], sha, online, obj)

    def binary(cpv):
        sha = PINS["binaries"][cpv]
        path = check(unpack(sha, sha), binaries[cpv]["BINPKGMD5"], "md5")
        with tarfile.open(path) as gpkg:
            member, = [m for m in gpkg if m.name.endswith("/metadata.tar.xz")]
            with tarfile.open(fileobj=gpkg.extractfile(member), mode="r:xz") as meta:
                def field(key):
                    return meta.extractfile("metadata/" + key).read().decode().strip()

                require(field("CATEGORY") + "/" + field("PF") == cpv, f"wrong GPKG: {cpv}")
                for key in ("SLOT", "USE", "BUILD_TIME"):
                    require(field(key) == binaries[cpv][key], f"{cpv}: wrong {key}")

    unpack(base, "base.tar")
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(binary, binaries))
    return jobs


def sources(cache, online, cpvs, dest):
    from sources import Release, REV

    require(REV == release.SOURCES, "wrong source revision")
    src = Release(cache, offline=not online)
    files, archives = {}, {}
    for cpv in cpvs:
        target = TARGETS[cpv]
        folder = dest / cpv
        require(src.stage(cpv, target["use"], folder) == (1, 1), f"ambiguous recipe: {cpv}")
        recipe = json.loads((folder / "recipe.json").read_bytes())
        archive, = recipe["archives"]
        for key in ("file", "sha256"):
            require(archive[key] == target[key], f"wrong {key}: {cpv}")
        archives[cpv] = folder / "build/distfiles" / archive["file"]
        for name in recipe["files"]:
            data = (folder / "tree" / name).read_bytes()
            if name.endswith("/Manifest"):
                # The mirrored Manifests also contain AUX/EBUILD/MISC entries.
                data = b"".join(line for line in data.splitlines(True) if line.startswith(b"DIST "))
            files[name] = data
    with tarfile.open(cache / "tree.tgz", "r|gz") as tree:
        for member in tree:
            name = member.name.removeprefix("gentoo-" + release.TREE + "/")
            if name in files:
                require(member.isfile() and tree.extractfile(member).read() == files.pop(name),
                        f"source and tree disagree: {name}")
    require(not files, f"missing tree files: {list(files)}")

    proto = PINS["support"]["x11-base/xorg-proto-2025.1"]
    support = [fetch(cache / proto["file"], XORG, proto["sha256"], online)]
    for owner, name in [(GLIB, "distfiles/7d/glib-2.88.4.tar.xz"),
                        (GLIB, "distfiles/1c/gobject-introspection-1.86.0.tar.xz"),
                        (MIME, "distfiles/2f/shared-mime-info-2.5.1.tar.bz2")]:
        row = src.sources[owner, name]
        support.append(src.get(name, row["sha256"], row["size"]))
    expected = {r["file"]: r["sha256"] for r in PINS["support"].values()}
    require({p.name for p in support} == expected.keys(), "wrong support archives")
    for path in support:
        check(path, expected[path.name])
    return archives, support


def prepare(cache, cpvs, out):
    online = out is None
    if online:
        cache.mkdir(parents=True, exist_ok=True)
    sums = fetch(cache / "SHA256SUMS", PILOT + "SHA256SUMS", PILOT_SUMS, online)
    hashes = {name: sha for sha, name in map(str.split, sums.read_text().splitlines())}

    def pilot(name):
        return fetch(cache / Path(name).name, PILOT + name, hashes[name], online)

    ref = json.loads(pilot("provenance.json").read_bytes())
    require(ref["tree"] == release.TREE and ref["sources"] == release.SOURCES
            and ref["base_tar_sha256"] == release.DIGESTS["base.tar"], "wrong pilot")
    pilot("build/filter.py")
    tools = [pilot("build/configure.sh"), pilot("build/compile.sh"), HERE / "guest.sh"]
    for name, sha in ref["bald_scripts"].items():
        tools.append(check(DEBUG.parent / name, sha))
    tree = fetch(cache / "tree.tgz", "https://codeload.github.com/gentoo/gentoo/tar.gz/"
                 + release.TREE, ref["tree_archive_sha256"], online)
    jobs = indexes(cache, online)
    if online:
        with tempfile.TemporaryDirectory() as tmp:
            sources(cache, online, cpvs, Path(tmp))
        return

    out.mkdir()
    archives, support = sources(cache, online, cpvs, out / "sources")
    capture = out / "capture.sh"
    subprocess.run([sys.executable, "-B", DEBUG / "capture_archives.py", "--out", capture],
                   check=True)
    for cpv in cpvs:
        job = jobs[cpv]
        seed = out / "seeds" / cpv.replace("/", "__")
        (seed / "distfiles").mkdir(parents=True)
        for path in [*tools, capture, tree]:
            shutil.copyfile(path, seed / path.name)
        for path in [archives[cpv], *support]:
            shutil.copyfile(path, seed / "distfiles" / path.name)
        sums = {f"distfiles/{a['file']}": a["sha256"]
                for a in (TARGETS[cpv], *PINS["support"].values())}
        sums["tree.tgz"] = ref["tree_archive_sha256"]
        for name in job["dependencies"]:
            package = seed / "gpkg" / (name + ".tar")
            package.parent.mkdir(parents=True, exist_ok=True)
            digest = PINS["binaries"][name]
            shutil.copyfile(cache / digest, package)
            sums[package.relative_to(seed)] = digest
        (seed / "packages").write_text(cpv + "\n")
        (seed / "primary").write_text(TARGETS[cpv]["output"] + "\n")
        (seed / "package.use").write_text(job["package_use"])
        (seed / "providers.json").write_text(json.dumps(job["dependencies"], indent=2) + "\n")
        for path in sorted(seed.iterdir()):
            if path.is_file() and path.name not in sums:
                sums[path.name] = hashlib.sha256(path.read_bytes()).hexdigest()
        (seed / "inputs.sha256").write_text("".join(f"{h}  {p}\n" for p, h in sums.items()))
        print(cpv, archives[cpv].name, len(job["dependencies"]), "GPKGs")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("cpv", nargs="*", metavar="category/package-version")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--fetch", action="store_true")
    mode.add_argument("--stage", type=Path)
    args = parser.parse_args()
    if set(args.cpv) - TARGETS.keys() or len(set(args.cpv)) != len(args.cpv):
        parser.error("use distinct, exact CPVs from pins.json")
    prepare(args.cache, args.cpv or list(TARGETS), args.stage)
