"""Reconstruct the W33LegacyC input lock from verified public tables and sources.py."""

import hashlib
import json
from pathlib import Path
import sys
import tarfile
import tempfile

import pyarrow.parquet as pq

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
import retry_plan as release
import sources

BLUEZ = "net-wireless/bluez-5.87"
SPLITVT = "app-misc/splitvt-1.6.6_p7"
DEPS = {
    SPLITVT: [],
    "app-mobilephone/sobexsrv-1.0.1-r3": ["dev-libs/openobex-1.7.2-r3", BLUEZ],
    "games-mud/tf-5.0_beta8_p8-r1": ["dev-libs/libpcre-8.45-r4"],
    "media-gfx/gphotofs-1.0": ["dev-libs/glib-2.88.4-r1", "dev-libs/libltdl-2.5.4",
                               "media-libs/libgphoto2-2.5.34-r1", "sys-fs/fuse-3.18.3"],
}


# The historical LLD capture omits libltdl, and tf has no shipped record.
# Read the two additional GNU ld inputs directly from pinned GPKG payloads.
EXTRA_LIBS = {
    "dev-libs/libltdl-2.5.4": ("libltdl.so.7", "libltdl.so.7.3.3"),
    "dev-libs/libpcre-8.45-r4": ("libpcre.so", "libpcre.so.1.2.13"),
}


def extra_library(path, filename):
    with tarfile.open(path) as gpkg:
        member, = [m for m in gpkg if m.name.endswith("/image.tar.xz")]
        with tarfile.open(fileobj=gpkg.extractfile(member), mode="r:xz") as image:
            stream = image.extractfile("image/usr/lib64/" + filename)
            return hashlib.file_digest(stream, "sha256").hexdigest()


def rows(root, name, **options):
    path = root / (name + ".parquet")
    with path.open("rb") as stream:
        if hashlib.file_digest(stream, "sha256").hexdigest() != release.DIGESTS[path.name]:
            raise ValueError(f"wrong release table: {path.name}")
    for batch in pq.read_table(path, **options).to_batches(max_chunksize=256):
        yield from batch.to_pylist()


def generate(root):
    builds = list(rows(root, "packages", filters=[("cpv", "in", list(DEPS))]))
    if sorted(r["cpv"] for r in builds) != sorted(DEPS):
        raise ValueError("expected one build per CPV")
    splitvt, = [r for r in builds if r["cpv"] == SPLITVT]
    base = dict(json.loads(splitvt["dependencies"]))
    if len(base) != 304:
        raise ValueError("unexpected base")
    # tf did not build. Search successful jobs for its exact PCRE variant.
    needed = {name for group in DEPS.values() for name in group}
    variants = {}
    fields = ["base_sha256", "dependencies", "equal_use_substitutions"]
    for row in rows(root, "runtime", columns=fields):
        if row["base_sha256"] != release.DIGESTS["base.tar"]:
            continue
        for dep in row["dependencies"]:
            name = dep["cpv"]
            if name in needed and name not in row["equal_use_substitutions"]:
                variants.setdefault((name, dep["use"]), set()).add(dep["sha256"])

    filters = [("cpv", "in", list(DEPS)), ("origin", "=", "full-build"),
               ("role", "=", "shipped"), ("exit", "=", 0)]
    shipped = list(rows(root, "invocations", columns=["cpv", "inputs"], filters=filters))
    source = sources.Release(root / "sources", offline=True)
    targets, binaries = {}, {}
    for row in builds:
        cpv = row["cpv"]
        snap = dict(json.loads(row["dependencies"]))
        if (row["tree_commit"] != release.TREE or row["restrict"] or row["deps_exit"]
                or row["license"] != "GPL-2" or not base.items() <= snap.items()):
            raise ValueError(f"wrong tree, restrictions or dependencies: {cpv}")
        manifest = row["cp"] + "/Manifest"
        with tempfile.TemporaryDirectory(dir=root) as tmp:
            stage = Path(tmp)
            source.stage(cpv, row["use"], stage)
            recipe = json.loads((stage / "recipe.json").read_bytes())
            data = (stage / "tree" / manifest).read_bytes()
        config, = recipe["configurations"]
        if (recipe["revision"] != release.SOURCES or recipe["cpv"] != cpv
                or config["use"] != row["use"] or config["cpv"] != cpv):
            raise ValueError(f"wrong source configuration: {cpv}")
        files = recipe["files"]
        full_manifest = files[manifest]
        # The Git tree uses thin Manifests.
        dist = b"".join(line for line in data.splitlines(True) if line.startswith(b"DIST "))
        files[manifest] = hashlib.sha256(dist).hexdigest()
        archives = {a["file"]: a["sha256"] for a in recipe["archives"]}
        if sorted(archives) != sorted(Path(f).name for f in config["files"]):
            raise ValueError(f"source list mismatch: {cpv}")
        targets[cpv] = dict(use=row["use"], files=files, dependencies=DEPS[cpv],
                            full_manifest_sha256=full_manifest,
                            archives={f: archives[Path(f).name] for f in config["files"]})
        if row["build_ok"]:
            link, = [r for r in shipped if r["cpv"] == cpv]
            targets[cpv]["libraries"] = {
                i["path"]: dict(owner=i["owner"], sha256=i["sha256"])
                for i in link["inputs"] if i["owner"] in DEPS[cpv]
            }
        for name in DEPS[cpv]:
            meta = snap[name]
            digest, = variants[name, meta["USE"]]
            path = root / "cache" / digest
            data = path.read_bytes()
            if hashlib.sha256(data).hexdigest() != digest:
                raise ValueError(f"corrupt GPKG: {name}")
            md5 = hashlib.md5(data, usedforsecurity=False).hexdigest()
            # build-dataset.py sanitizes kernel-release in the public BlueZ GPKG.
            if md5 != meta["BINPKGMD5"] and name != BLUEZ:
                raise ValueError(f"wrong GPKG variant: {name}")
            if name in EXTRA_LIBS:
                alias, filename = EXTRA_LIBS[name]
                libraries = targets[cpv].setdefault("libraries", {})
                libraries["/usr/lib64/" + alias] = dict(owner=name, sha256=extra_library(path, filename))
            binaries[name] = dict(sha256=digest, md5=md5, use=meta["USE"],
                                  slot=meta["SLOT"], build_time=meta["BUILD_TIME"])
            if name == BLUEZ:
                binaries[name]["historical_md5"] = meta["BINPKGMD5"]
    base_object = dict(sha256=release.DIGESTS["base.tar"])
    objects = [base_object, *binaries.values()]
    filters = [("sha256", "in", [o["sha256"] for o in objects])]
    locations = list(rows(root, "objects", filters=filters))
    for obj in objects:
        loc, = [r for r in locations if r["sha256"] == obj["sha256"]]
        obj.update({k: loc[k] for k in ("pack", "stored_size", "offset")})
    return dict(targets=targets, binaries=binaries, base=base_object,
                inventory_sha256=hashlib.sha256(splitvt["dependencies"].encode()).hexdigest())


if __name__ == "__main__":
    print(json.dumps(generate(Path(sys.argv[1])), sort_keys=True, indent=2))
