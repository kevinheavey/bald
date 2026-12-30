#!/usr/bin/env python3
"""Stage private dev-libs/expat-2.11.0 evidence from pinned public inputs."""

import argparse
import os
import subprocess
import sys
import tarfile
from collections import Counter
from pathlib import Path

import duckdb
import zstandard
from elftools.common.exceptions import ELFError

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import expat_debug
import expat_index as index
import expat_installed as installed
import expat_sources as sources
import owner_paths
from base_evidence import require, sha
from expat_sources import ARCHIVE, CP, CPV, EBUILD, SIBLING, SIBLING_SUM, TREE
from review_metadata import encode
from shared_inputs.Flex.recover_flex import MANIFESTS, PILOT, ROOT, SOURCE

DIST_SHA256 = "61e7614b602201c28a189dafee78f5bceaee192bbde46a930752ff09cf5542fa"


def recover(cache, out, fetch=False):
    require(not out.exists() and not out.is_symlink(), "use a new output directory")
    duckdb.execute("SET threads=3")
    release, pins = index.public(cache, fetch)
    archive = index.download(release, "dist/" + ARCHIVE, sources.MIRROR, DIST_SHA256)
    upstream = index.download(release, "upstream/" + ARCHIVE, sources.UPSTREAM, DIST_SHA256)
    tree = index.download(release, "tree.tgz", sources.TREE_URL, pins["tree_archive_sha256"])
    files = sources.members(archive)
    pkg, license_row, runtime, links = index.target(release)
    base_id = pins["base_tar_sha256"]
    [gpkg] = runtime["target_binpkgs"]
    path, coordinates = index.base_tar(release, pins)
    with tarfile.open(path, "r:") as tar:
        base = owner_paths.Base(tar)
        vdb, image, read = installed.base_files(base)
        flags = installed.settings(vdb, base=True)
        dist, source = sources.source_recipe(release, tree, pins, archive, upstream, flags, read)
        ebuild = source["tree_files"][CP + "/" + EBUILD]
        reference = installed.installation(vdb, image, flags, files, ebuild)
        objects, raw = index.objects(release, base_id, gpkg, links, reference["elf"])
        record = objects[base_id]
        require(
            (record["offset"], record["stored_size"], record["size"]) == coordinates
            and raw[reference["elf"][installed.LIB]["sha256"]] == image[installed.LIB],
            "base pack or shared object differs",
        )
        shared, cases, counts = index.references(release, base, reference, objects)

    meta, target_image = installed.package(raw[gpkg])
    built = installed.settings(meta, base=False)
    target = installed.installation(meta, target_image, built, files, ebuild)
    require(
        not reference["repo_revisions"] and target["repo_revisions"] == {"gentoo": TREE},
        "unexpected repository revisions",
    )
    require(
        image.keys() == target_image.keys()
        and {p for p in image if image[p] != target_image[p]} == reference["elf"].keys(),
        "unexpected differences between installed images",
    )
    for k in ("USE", "IUSE", "LICENSE", "SLOT", "RESTRICT", "CFLAGS", "CXXFLAGS", "LDFLAGS"):
        require(pkg[k.lower()] == flags[k] == built[k], f"release and installed {k} differ")
    require(
        pkg["self"]
        == dict(
            USE=built["USE"], SLOT=built["SLOT"], BUILD_TIME=built["BUILD_TIME"], BINPKGMD5=None
        ),
        "wrong release build",
    )
    target["shipped"] = installed.shipped(links, runtime, target, files, raw)
    target["link_roles"] = Counter(r["role"] for r in links)
    target.update(gpkg_sha256=gpkg, package=pkg, license_row=license_row)

    debug = expat_debug.debug_target(release, pins, dist, files, target, links)

    out.mkdir(mode=0o700)
    owner, docs, internal = sources.notices(release, files, out, debug["units"])
    debug["internal_notices"] = internal
    recipe = dict(
        cpv=CPV,
        location="var/db/pkg/" + CPV,
        flags=flags,
        archives=[dist],
        ebuild_sha256=ebuild,
        build_environment_sha256=reference["build_environment_sha256"],
    )
    digests = {}

    def write(name, value):
        data = encode(value)
        with (out / name).open("xb") as f:
            f.write(data)
        digests[name] = sha(data)
        return digests[name]

    report = {
        "owners": {CPV: owner},
        "packages": {},
        "review_required": True,
        "base_recipes_sha256": write("base-recipes.json", [recipe]),
        "references_sha256": write("references.json", cases),
        "base": reference,
        "target": target,
        "inputs": {shared["sha256"]: shared},
        "release_summary": counts,
        "documentation": docs,
        "source": source,
        "objects": objects,
        "ranges": index.RANGES,
        "pilot": PILOT,
        "pilot_expat_inputs": 0,
        "pilot_provenance": pins,
        "pilot_invocations": index.pilot_cases(release, reference["elf"]),
        "release": ROOT,
        "sources": SOURCE,
        "manifests": MANIFESTS | {SIBLING: SIBLING_SUM},
        "debug_samples": index.SAMPLES,
        "debug_target": debug,
        "limitations": [
            "The base has no recorded repository revision. Matching metadata and selected archives "
            "cannot establish the original build inputs or reproduce the installed binaries.",
            "Only the narrow base library has verified shared input bytes. The GCC 15 path is "
            "absent in the base. The release target has different installed ELF files.",
            "Consumer dependency snapshots describe full builds. Input observations include tests, "
            "probes and failures. They do not establish retention or runtime use.",
            "The older debug target has separate release references. DWARF filenames and role "
            "hints cannot prove installed source bytes or debug shipment.",
            "No private capture, legal review, host scan, application test or replay.",
        ],
    }
    write("evidence.json", report)
    return digests


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument(
        "--fetch", action="store_true", help="fetch missing public inputs anonymously"
    )
    args = parser.parse_args()
    os.umask(0o077)
    try:
        for name, digest in recover(**vars(args)).items():
            print(digest, name)
    except (
        ValueError,
        KeyError,
        TypeError,
        OSError,
        EOFError,
        tarfile.TarError,
        duckdb.Error,
        subprocess.CalledProcessError,
        zstandard.ZstdError,
        ELFError,
    ) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
