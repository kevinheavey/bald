"""Regenerate W33Xlibs inputs from the pinned release and source tables."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import sys

import pyarrow.parquet as pq

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import retry_plan as release

TARGETS = (
    "app-editors/nedit-5.8", "media-libs/imlib-1.9.15-r9", "media-sound/tk707-0.8-r2",
    "x11-libs/fox-1.7.85", "x11-misc/kbdd-0.7.1",
)
# Compile subset of each target's installed snapshot. Retain the Xlib headers
# and support libraries even when --as-needed dropped them from its runtime.
LIBS = {
    "dev-lang/tcl", "dev-lang/tk", "dev-libs/glib", "media-libs/alsa-lib",
    "media-libs/fontconfig", "media-libs/freetype", "media-libs/giflib", "media-libs/glu",
    "media-libs/libglvnd", "media-libs/libjpeg-turbo", "media-libs/libpng", "media-libs/tiff",
    "x11-libs/motif",
}


def generate(root):
    def rows(table, **options):
        path = root / (table + ".parquet")
        with path.open("rb") as stream:
            if hashlib.file_digest(stream, "sha256").hexdigest() != release.DIGESTS[path.name]:
                raise ValueError(f"wrong index: {path.name}")
        return pq.read_table(path, **options).to_pylist()

    def targets(table):
        return rows(table, filters=[("cpv", "in", TARGETS)])

    base = release.DIGESTS["base.tar"]
    variants = {}
    for row in rows("runtime", columns=["base_sha256", "dependencies", "equal_use_substitutions"]):
        if row["base_sha256"] == base:
            for dep in row["dependencies"]:
                if dep["cpv"] not in row["equal_use_substitutions"]:
                    variants.setdefault((dep["cpv"], dep["use"]), set()).add(dep["sha256"])

    configs = targets("configurations")
    sources = {(r["cpv"], r["file"]): r["sha256"] for r in targets("sources")}
    packages, binaries = {}, {}
    for row in targets("packages"):
        cpv = row["cpv"]
        if row["tree_commit"] != release.TREE or row["deps_exit"] != 0 or row["restrict"]:
            raise ValueError(cpv)
        config, = [r for r in configs if r["cpv"] == cpv and r["use"] == row["use"]]
        archives = {name: sources[cpv, name] for name in config["files"]}
        deps = []
        for name, info in json.loads(row["dependencies"]):
            cp = re.split(r"-[0-9]", name, maxsplit=1)[0]
            if cp not in LIBS and not cp.startswith("x11-libs/lib"):
                continue
            if cpv == "x11-misc/kbdd-0.7.1" and cp == "media-libs/libjpeg-turbo":
                continue  # Pillow's dependency, not used by kbdd.
            sha, = variants[name, info["USE"]]
            binary = dict(sha256=sha, md5=info["BINPKGMD5"], use=info["USE"])
            if binaries.setdefault(name, binary) != binary:
                raise ValueError(f"conflicting variants of {name}")
            deps.append(name)
        packages[cpv] = dict(ebuild=config["ebuild"].removeprefix("gentoo/"),
                             ebuild_sha256=config["ebuild_sha256"], archives=archives,
                             use=row["use"], package_use=row["package_use"], dependencies=sorted(deps))
    if set(packages) != set(TARGETS):
        raise ValueError("incomplete package table")
    objects = [dict(sha256=base), *binaries.values()]
    locations = rows("objects", columns=["sha256", "pack", "offset", "stored_size"],
                     filters=[("sha256", "in", [o["sha256"] for o in objects])])
    for obj in objects:
        location, = [r for r in locations if r["sha256"] == obj["sha256"]]
        obj.update(location)
    return dict(packages=packages, binaries=binaries, base=objects[0])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("indexes", type=Path)
    print(json.dumps(generate(parser.parse_args().indexes), sort_keys=True, indent=2))
