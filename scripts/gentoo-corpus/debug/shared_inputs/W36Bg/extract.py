#!/usr/bin/env python3
# /// script
# requires-python = ">=3.11"
# dependencies = [
#     "duckdb==2.0.1", "pyarrow==27.0.0", "pyelftools==0.33", "zstandard==0.26.0",
# ]
# ///
"""Recover private, unapproved bglibs reviewer evidence at fixed public revisions."""

import argparse
import json
import os
import subprocess
import sys
import tarfile
import tempfile
from pathlib import Path

import duckdb
import zstandard
from elftools.common.exceptions import ELFError

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from review_owners import require, sha
from shared_inputs.Flex.recover_flex import PILOT, ROOT, SOURCE, TREE, Release
from shared_inputs.W36Bg import bg_debug, bg_release, bg_sources
from shared_inputs.W36Bg.bg_installed import CLI, DEP, REAL, inspect_build
from shared_inputs.W36Bg.bg_sources import CPV, DIST, PF
from validate import PINS

LIMITS = [
    "Public reference only. The specified pilot has two unrelated links. This "
    "extraction does not inspect private captures, the base tar or private replay.",
    "The release target and the installed dependency are distinct builds. "
    "Only the dependency matches the consumer inputs. Check every private build.",
    "Runtime paths and build IDs describe the release. Published debug links "
    "keep their recorded roles. Recheck the actual output and installation for "
    "each proposed role. An archive input alone does not prove member retention.",
    "All six bcron debug case IDs differ when recomputed from the public fields "
    "with build-dataset.py. They cannot authenticate private captures. The "
    "bg-installer path has conflicting full-build and test-build role labels.",
    "Only the stated ranges of release packs were read. Index and object hashes "
    "do not authenticate signatures or establish a reproducible build. Six "
    "generated C units have rules but no source member. Review omitted material.",
]


class TracedRelease(Release):
    """Keep the names and verified digests of exactly the public files read."""

    def __init__(self, cache, offline):
        self.read = {}
        super().__init__(cache, offline)

    def file(self, base, name, digest=None):
        path = super().file(base, name, digest)
        self.read.setdefault(base, {})[name] = path.name
        return path


def write(root, name, value):
    data = (json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + "\n").encode()
    with (root / name).open("xb") as stream:
        stream.write(data)
    return sha(data)


def recipe(dependency, source):
    return {
        "cpv": CPV,
        "location": PF + "-1/metadata.tar.zst!metadata",
        "gpkg_sha256": DEP,
        "flags": dependency["flags"],
        "ebuild_sha256": dependency["ebuild_sha256"],
        "build_environment_sha256": dependency["build_environment_sha256"],
        "archives": [dict(file=DIST, size=source["size"], sha256=source["sha256"],
                          url=SOURCE + source["file"])],
    }


def recover(release, out, cross_check):
    pins = bg_release.provenance(release)
    source, files, pieces = bg_sources.source(release, TREE, cross_check)
    rules = bg_debug.rules(files)
    products, links, runtime, index = bg_release.references(release)
    data, entries, ranges = bg_release.objects(release, products, runtime)
    (target_hash,) = runtime[CPV]["target_binpkgs"]
    target, _ = inspect_build(data[target_hash], source, files, TREE, rules, False)
    dependency, image = inspect_build(data[DEP], source, files, TREE, rules, True)
    require(target["elfs"][REAL]["exports_sha256"] == dependency["elfs"][REAL]["exports_sha256"]
            and target["archives"][CLI]["evidence"] == dependency["archives"][CLI]["evidence"],
            "exports or CLI archive members disagree")
    metadata = bg_release.packages(release, target, dependency, runtime)
    paths = bg_release.aliases(image, data)
    consumers = bg_release.consumer_roles(links, runtime, data, paths)
    bcron = bg_debug.compare(release, pins, dependency, source, files, pieces, consumers, paths, data)
    debug = bg_debug.debug_part(release, bg_release.TARGET, source, dependency["flags"], data)
    roles, units = bg_debug.target_roles(
        products, runtime[CPV], target, debug, data, source, files, rules
    )
    require(units["crypto/.libs/surfrand.o"]["defines"] == dependency["elfs"][REAL]["surfrand"],
            "different surfrand exports")
    for row in [*roles.values(), *bcron]:
        row["release_hint"] = bg_debug.role_hint(row, index)
    require(all(row["case_id_matches"] for row in roles.values())
            and not any(row["case_id_matches"] for row in bcron)
            and roles["bg-installer"]["release_hint"]["reason"] == "conflicting-release-roles",
            "unexpected exported case identities or installer role evidence")
    owner = bg_sources.notices(release, pieces, out / "sources")
    reports = {
        "base-recipes.json": [recipe(dependency, source["source"])],
        "sources.json": source,
        "installed.json": dict(**metadata, target=target, dependency=dependency),
        "roles.json": dict(target=roles, release_consumers=consumers, debug_consumers=bcron),
        "objects.json": dict(release=entries, ranges=ranges, units=units, libraries=rules,
                             debug=debug[1]),
    }
    evidence = {
        "review_required": True,
        "redistributable": False,
        "owners": {CPV: owner},
        "packages": {},
        "paths": paths,
        "limitations": LIMITS,
        "provenance": {
            "public": ROOT, "pilot": PILOT, "sources": SOURCE, "tree": TREE,
            "recorded_releases": {base: meta["release"] for base, meta in pins.items()},
            "base_tar_sha256": PINS["base_tar_sha256"],
            "profile": PINS["profile"], "linker_sha256": PINS["linker_sha256"],
            "verified_files": release.read,
        },
        "files": {name: write(out, name, obj) for name, obj in reports.items()},
    }
    return write(out, "evidence.json", evidence)


def build(cache, out, fetch=False, cross_check=False):
    require(fetch or not cross_check, "--cross-check requires --fetch")
    require(not os.path.lexists(out) and not cache.resolve().is_relative_to(out.resolve()),
            "expected a new output directory separate from the cache")
    duckdb.execute("SET threads = 3")
    release = TracedRelease(cache, offline=not fetch)
    out.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        stage = Path(tmp) / "private"
        stage.mkdir(mode=0o700)
        digest = recover(release, stage, cross_check)
        require(not os.path.lexists(out), "output appeared during extraction")
        stage.rename(out)
    return digest


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("cache", type=Path, help="private SHA-256 cache, offline by default")
    parser.add_argument("out", type=Path, help="new private directory")
    parser.add_argument("--fetch", action="store_true", help="fetch missing pinned public bytes")
    parser.add_argument("--cross-check", action="store_true",
                        help="also compare upstream, Gentoo mirror and Git tree over HTTPS")
    args = parser.parse_args(argv)
    try:
        digest = build(args.cache, args.out, args.fetch, args.cross_check)
    except (OSError, ValueError, TypeError, KeyError, IndexError, RuntimeError, ELFError,
            subprocess.CalledProcessError, tarfile.TarError, duckdb.Error, zstandard.ZstdError) as exc:
        parser.error(str(exc))
    print(f"{digest}  {args.out / 'evidence.json'}")
    if args.cross_check:
        print("Verified upstream, Gentoo mirror and Git tree")
    return 0


if __name__ == "__main__":
    os.umask(0o077)
    raise SystemExit(main())
