#!/usr/bin/env python3
"""Extract private c-ares review evidence offline. See README.md for cache preparation."""

import argparse
import json
import subprocess
import sys
import tarfile
import tempfile
from collections import Counter
from pathlib import Path

import pyarrow.compute as pc
import pyarrow.parquet as pq
import zstandard

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import case_duplicates
import owner_paths
from base_evidence import SOURCES, require, sha, verify
from review_metadata import encode
from review_owners import unique
from shared_inputs.Curl import extract as curl
from shared_inputs.IntlBase.intl_base import PART as PILOT
from shared_inputs.IntlBase.intl_base import manifest
from validate import PINS

import cares_installed as installation
import cares_sources as sources
from cares_installed import ARCHIVE, CASE, CP, CPV, LIB, PACKAGE, REAL, SHARED

OBSERVED = "gentoo-debug/recovery-20261229/w037/part-03"
OBSERVED_SUM = "e5f0c3704700a8b1b693ca5c46402988d1cc38deaf16332040880ed833103672"
RANGES = {
    "data/pack-00007.tar": (
        114842112,
        114962023,
        "b926c246441168e55fa2b9a32c996bf527e46cffe469c314c235426d24b130dc",
    ),
    "data/pack-00144.tar": (
        311616000,
        314010123,
        "a33855f2f1dcefa92fdb3ef24a3d6b54ed68f7768a75284c320ae33b32b06292",
    ),
}


def rows(root, table, targets=(CPV,), **kwargs):
    return pq.read_table(
        root / (table + ".parquet"), filters=[("cpv", "in", list(targets))], **kwargs
    ).to_pylist()


def checksums(root):
    pilot, observed = root / "pilot", root / "observed"
    sums = manifest(pilot / "SHA256SUMS", curl.PILOT)
    for name in (
        "provenance.json",
        "recipes.json",
        "base-recipes.json",
        "packages.parquet",
        "invocations.parquet",
        "objects.parquet",
        "licenses.parquet",
        "sources.parquet",
    ):
        verify(pilot / name, sums[name])
    pins = json.loads((pilot / "provenance.json").read_bytes())
    require(
        all(pins[k] == v for k, v in PINS.items()) and pins["sources"] == SOURCES,
        "pilot provenance mismatch",
    )
    for name, digest in pins["release_files"].items():
        verify(root / name, digest)
    release = manifest(root / "SHA256SUMS", pins["release_files"]["SHA256SUMS"])
    src = manifest(root / "src/SHA256SUMS", pins["release_files"]["src/SHA256SUMS"])
    for name, digest in pins["release_files"].items():
        if not name.endswith("SHA256SUMS"):
            expected = src[name[4:]] if name.startswith("src/") else release[name]
            require(expected == digest, f"inconsistent index pin {name}")
    verify(root / "runtime.parquet", release["runtime.parquet"])
    verify(root / "base.tar", pins["base_tar_sha256"])
    verify(root / "src/variants.parquet", src["variants.parquet"])
    for table in ("configurations", "sources", "variants"):
        require(not rows(root / "src", table), f"unexpected c-ares row in {table}")
    require(
        not any("/net-dns/c-ares/" in name or name.endswith("/" + ARCHIVE) for name in src),
        "unexpected source listing",
    )
    extras = manifest(observed / "SHA256SUMS", OBSERVED_SUM)
    for name in (
        "provenance.json",
        "installed-sources.json",
        "input-owners.json",
        "invocations.parquet",
        "objects.parquet",
        "licenses.parquet",
        "sources.parquet",
        f"notices/{ARCHIVE}-LICENSE.md.txt",
        f"notices/{ARCHIVE}-AUTHORS.txt",
    ):
        verify(observed / name, extras[name])
    for term in ("MIT", "ISC"):
        require(
            extras[f"notices/{term}.txt"] == src["gentoo/licenses/" + term], f"published {term}"
        )
    aux = json.loads((observed / "provenance.json").read_bytes())
    require(
        all(aux[k] == pins[k] for k in ("base_tar_sha256", "tree", "tree_archive_sha256"))
        and aux["source_release"] == SOURCES
        and aux["release_files"]["runtime.parquet"] == release["runtime.parquet"]
        and aux["release_files"]["SHA256SUMS"] == pins["release_files"]["SHA256SUMS"],
        "other debug shard provenance",
    )
    return src


def pilot_check(pilot):
    links = pq.read_table(pilot / "invocations.parquet").to_pylist()
    inputs = [i for r in links for i in r["inputs"]]
    objects = pq.read_table(pilot / "objects.parquet").to_pylist()
    require(
        len(links) == 2
        and len(inputs) == 38
        and all(
            i["owner"] != CPV and i["sha256"] != SHARED and "libcares.so" not in i["path"]
            for i in inputs
        )
        and all(CPV not in obj["owners"] and obj["sha256"] != SHARED for obj in objects)
        and all(
            CPV not in r["owners"] and r["cpv"] != CPV
            for r in pq.read_table(pilot / "packages.parquet").to_pylist()
        )
        and not rows(pilot, "licenses")
        and not rows(pilot, "sources")
        and all(
            row["cpv"] != CPV
            for name in ("base-recipes", "recipes")
            for row in json.loads((pilot / (name + ".json")).read_bytes())
        ),
        "pilot coverage changed",
    )
    return {"case_ids": [r["case_id"] for r in links], "inputs": len(inputs), "matches": 0}


def target(root):
    (release,) = rows(root, "packages")
    (terms,) = rows(root, "licenses")
    (runtime,) = rows(root, "runtime")
    require(
        release["cp"] == CP
        and release["tree_commit"] == PINS["tree"]
        and release["build_ok"]
        and release["lld_exit"] == 0
        and release["keyword"] == "amd64"
        and terms
        == {
            "cpv": CPV,
            "uses": ["input", "runtime", "target"],
            "license": "MIT ISC",
            "license_variants": ["MIT ISC"],
        }
        and rows(root / "observed", "licenses") == [terms],
        "release package or terms",
    )
    require(
        runtime["base_sha256"] == PINS["base_tar_sha256"]
        and runtime["target_binpkgs"] == [PACKAGE]
        and runtime["dependencies"] == []
        and runtime["outputs"] == [{"path": REAL, "case_id": CASE}]
        and not runtime["unpublished_outputs"],
        "release runtime target",
    )
    (probe,) = runtime["probes"]
    require(
        probe["key"] == REAL + " dlopen" and probe["exit"] == "0" and not probe["reference_flaky"],
        "recorded dlopen probe",
    )
    (dep,) = [d for name, d in json.loads(release.pop("dependencies")) if name == CPV]
    links = rows(root, "invocations")
    (linked,) = [r for r in links if r["role"] == "shipped"]
    require(
        linked["case_id"] == CASE
        and linked["machine"] == "x86-64"
        and linked["origin"] == "full-build"
        and linked["flavor"] == "lld"
        and linked["exit"] == 0
        and linked["output_kind"] == "dyn"
        and linked["output"] == ".libs/" + Path(REAL).name
        and "-shared" in linked["args"]
        and linked["replay_status"] == "identical",
        "release shipped case",
    )
    require(
        Counter(r["role"] for r in links)
        == {
            "configure-probe": 16,
            "build-internal": 2,
            "test": 5,
            "shipped": 1,
        },
        "unexpected c-ares target links",
    )
    summary = [
        {
            k: r[k]
            for k in (
                "case_id",
                "origin",
                "role",
                "exit",
                "output",
                "output_size",
                "output_sha256",
                "output_build_id",
                "machine",
                "flavor",
                "cwd",
                "output_kind",
                "replay_status",
            )
        }
        for r in links
    ]
    return (
        release,
        dep,
        linked,
        {
            "case_id": CASE,
            "package": release,
            "links": summary,
            "installed_path": REAL,
            "binpkg": PACKAGE,
            "recorded_probe": {"key": probe["key"], "exit": probe["exit"]},
        },
    )


def objects(root, linked):
    base = PINS["base_tar_sha256"]
    local = [i["sha256"] for i in linked["inputs"] if not i["owner"]]
    wanted = {base, PACKAGE, SHARED, linked["output_sha256"], *local}
    table = pq.read_table(root / "objects.parquet", filters=[("sha256", "in", list(wanted))])
    index = unique((r["sha256"], r) for r in table.to_pylist())
    require(
        index.keys() == wanted
        and index[SHARED]["shared"]
        and index[SHARED]["packages"] == 34
        and not index[PACKAGE]["shared"]
        and not index[linked["output_sha256"]]["shared"],
        "object index coverage",
    )
    with tarfile.open(root / "data/pack-00004.tar", mode="r:") as pack:
        (member,) = pack.getmembers()
        require(
            index[base]["pack"] == "data/pack-00004.tar"
            and member.isfile()
            and member.name == base + ".zst"
            and member.offset_data == index[base]["offset"]
            and member.size == index[base]["stored_size"]
            and (root / "base.tar").stat().st_size == index[base]["size"],
            "runtime pack",
        )
    ranges = {}
    for name, (start, end, digest) in RANGES.items():
        path = root / "data" / (Path(name).stem.removeprefix("pack-") + ".range")
        verify(path, digest)
        require(path.stat().st_size == end - start + 1, f"range length {name}")
        ranges[name] = (path.read_bytes(), start)
    data = {
        d: installation.frame(*ranges[obj["pack"]], obj) for d, obj in index.items() if d != base
    }
    debug = pq.read_table(root / "observed/objects.parquet").to_pylist()
    (obj,) = [o for o in debug if o["sha256"] == SHARED or CPV in o["owners"]]
    blob = (root / "observed/library.range").read_bytes()
    require(
        obj["owners"] == [CPV]
        and obj["shared"]
        and obj["release_match"]
        and obj["pack"] == "data/pack-00000.tar"
        and obj["member"] == SHARED + ".zst"
        and blob == ranges["data/pack-00007.tar"][0]
        and installation.frame(blob, 60941824, obj) == data[SHARED],
        "debug library",
    )
    return index, data, obj


def observations(path, extra=()):
    """Select by claim, digest or installed filename so that a conflict cannot disappear."""
    columns = ["cpv", "case_id", "role", "exit", "origin", "args", "inputs", *extra]
    for batch in pq.ParquetFile(path).iter_batches(2048, columns=columns):
        groups = batch.column("inputs")
        flat = groups.flatten()
        mask = pc.or_kleene(
            pc.equal(flat.field("owner"), CPV), pc.equal(flat.field("sha256"), SHARED)
        )
        for key in ("path", "real_path"):
            mask = pc.or_kleene(mask, pc.match_substring(flat.field(key), "libcares.so"))
        indices = pc.indices_nonzero(mask)
        if not len(indices):
            continue
        parents = groups.value_parent_indices().take(indices)
        for i, j in zip(parents.to_pylist(), indices.to_pylist(), strict=True):
            yield batch.slice(i, 1).to_pylist()[0], j - groups.offsets[i].as_py(), flat[j].as_py()


def debug_references(index, aliases):
    """Optional public lookups only. Published IDs cannot identify raw captures."""
    _, *parts = case_duplicates.pinned(index)
    uses = []
    for path in parts:
        for row, number, item in observations(path, ("argv0", "cwd", "env")):
            name = item["path"]
            require(
                item["owner"] == CPV
                and row["cpv"] != CPV
                and name in aliases
                and aliases[name]
                == {k: json.loads(item[k]) if k == "symlinks" else item[k] for k in aliases[name]},
                f"unverified debug use in {path}",
            )
            identity = case_duplicates.evidence(row, True)
            uses.append(
                {
                    "part": path.parent.relative_to(index).as_posix(),
                    "case_id": row["case_id"],
                    "recomputed": identity["canonical"],
                    "cpv": row["cpv"],
                    "origin": row["origin"],
                    "role": row["role"],
                    "exit": row["exit"],
                    "path": name,
                    "index": number,
                    "base_curl": any(i["sha256"] == curl.DIGEST for i in row["inputs"]),
                }
            )
    return {
        "revision": case_duplicates.REVISION,
        "debug_index_manifest_sha256": case_duplicates.DEBUG,
        "indexes": len(parts),
        "owner": CPV,
        "sha256": SHARED,
        "uses": uses,
    }


def references(root, linked, library):
    aliases, local, records = {}, [], {}
    for group, directory in (("release", root), ("observed", root / "observed")):
        uses = []
        for r, number, i in observations(directory / "invocations.parquet"):
            row = {k: r[k] for k in ("case_id", "cpv", "role", "origin", "exit")}
            row.update(index=number, path=i["path"])
            if r["cpv"] == CPV:
                require(
                    group == "release"
                    and not i["owner"]
                    and not i["response_file"]
                    and i["sha256"] == linked["output_sha256"]
                    and i["size"] == linked["output_size"]
                    and i["real_path"] == linked["cwd"] + "/" + linked["output"],
                    "unverified build-local library",
                )
                local.append(dict(row, sha256=i["sha256"], real_path=i["real_path"]))
                continue
            require(
                i["owner"] == CPV
                and i["sha256"] == SHARED
                and i["real_path"] == REAL
                and i["size"] == library["size"]
                and i["response_file"] is False,
                "inconsistent shared library",
            )
            alias = {k: i[k] for k in ("path", "sha256", "size", "real_path", "response_file")}
            alias["symlinks"] = json.loads(i["symlinks"])
            require(aliases.setdefault(i["path"], alias) == alias, "conflicting aliases")
            row["arguments"] = [
                a for a in r["args"] if a in {i["path"], "-lcares", "-l:" + Path(i["path"]).name}
            ]
            row["base_curl"] = any(v["sha256"] == curl.DIGEST for v in r["inputs"])
            if group == "release" and not row["arguments"]:
                require(i["path"] == LIB + ".2" and row["base_curl"], "unexplained SONAME")
            uses.append(row)
        records[group] = uses
    require(
        Counter(r["role"] for r in local) == {"build-internal": 2, "test": 5}
        and len({r["case_id"] for r in records["release"]}) == len(records["release"]) == 812
        and len(records["observed"]) == 14
        and len(aliases) == 5,
        "input coverage",
    )
    return aliases, dict(records, build_local=local)


def dependencies(root, refs, installed, target_dep, target_flags):
    consumers = {r["cpv"] for r in refs["release"]}
    packages = rows(root, "packages", consumers, columns=["cpv", "dependencies"])
    require(
        {r["cpv"] for r in packages} == consumers and len(packages) == 34,
        "consumer package coverage",
    )
    keys = ("USE", "SLOT", "BUILD_TIME", "BINPKGMD5")
    expected = {k: installed["flags"][k] for k in keys}
    for row in packages:
        deps = [v for k, v in json.loads(row["dependencies"]) if k == CPV]
        require(deps == [expected], f"dependency snapshot {row['cpv']}")
    require(
        target_dep == {k: target_flags.get(k) for k in keys} and target_dep != expected,
        "same-CPV target snapshot",
    )
    folder = root / "observed"
    owner = json.loads((folder / "input-owners.json").read_bytes())[CPV]
    require(
        owner.pop("cpv") == CPV and owner == {k: installed["flags"][k] for k in owner},
        "published installed owner",
    )
    recovered = json.loads((folder / "installed-sources.json").read_bytes())[CPV]
    require(
        recovered
        == {
            "cpv": CPV,
            "ebuild_sha256": installed["ebuild_sha256"],
            "equivalent": True,
            "environment_sha256": installed["build_environment_sha256"],
            "files": [ARCHIVE],
        },
        "published installed sources",
    )
    return {"consumer_cpvs": sorted(consumers), "base": expected, "target": target_dep}


def recover(root, out, debug_index):
    source_sums = checksums(root)
    pilot = pilot_check(root / "pilot")
    release, dep, linked, role = target(root)
    index, blobs, debug_obj = objects(root, linked)
    aliases, refs = references(root, linked, index[SHARED])
    with tarfile.open(root / "base.tar", "r:") as tar:
        base = owner_paths.Base(tar)
        installed, target_build, metadata, image = installation.installations(
            base, aliases, blobs, linked, release
        )
        tree = sources.gentoo(root, base, source_sums, installed, metadata)
    snapshots = dependencies(root, refs, installed, dep, target_build["flags"])
    (published,) = rows(root / "observed", "sources")
    files, recipe, signing = sources.distfile(root, published, metadata, installed)
    units = installation.units(files, linked, blobs)
    matches = sources.installed_sources(image, files)
    owner, origins = sources.notices(root, out, files)

    def write(name, value):
        data = encode(value)
        (out / name).write_bytes(data)
        return sha(data)

    # This optional index audit is independent of the private binding inputs.
    if debug_index is not None:
        write("debug-references.json", debug_references(debug_index, aliases))
    artifacts = {
        "base-recipes.json": write("base-recipes.json", [recipe]),
        "references.json": write("references.json", refs),
        "attribution.json": write(
            "attribution.json",
            {
                "archive": published,
                "notices": origins,
                "release_objects": units,
                "installed_files": matches,
                "tree_files": tree,
                "object_index": index,
            },
        ),
    }
    return write(
        "evidence.json",
        {
            "owners": {CPV: owner},
            "packages": {},
            "review_required": True,
            "artifacts": artifacts,
            "revision": case_duplicates.REVISION,
            "sources": SOURCES,
            "tree": PINS["tree"],
            "pilot": dict(pilot, path=PILOT, manifest_sha256=curl.PILOT, release=PINS["release"]),
            "observed": {"path": OBSERVED, "manifest_sha256": OBSERVED_SUM, "object": debug_obj},
            "release_files": PINS["release_files"],
            "base_tar_sha256": PINS["base_tar_sha256"],
            "ranges": {
                n: dict(start=a, end_inclusive=b, sha256=d) for n, (a, b, d) in RANGES.items()
            },
            "shared_object": index[SHARED],
            "aliases": aliases,
            "installed": installed,
            "snapshots": snapshots,
            "target": dict(role, build=target_build),
            "archive": published,
            "upstream": sources.UPSTREAM,
            "signature": signing,
            "source_index_rows": {"sources": 0, "configurations": 0, "variants": 0},
            "variants_sha256": source_sums["variants.parquet"],
            "role_limits": [
                "Role labels and dlopen status are published observations. No private case was selected.",
                "Rows include probes, tests and a failed link. Input presence cannot prove retention.",
                "STT_FILE names identify source candidates. The base and target are different builds.",
            ],
        },
    )


def extract(root, out, debug_index=None):
    require(not out.exists() and not out.is_symlink(), "expected a fresh private directory")
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        digest = recover(root.resolve(strict=True), Path(tmp), debug_index)
        Path(tmp).rename(out)
    return digest


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument(
        "--debug-index",
        type=Path,
        help="also audit the revision's 399 cached debug invocation indexes",
    )
    args = parser.parse_args()
    try:
        print(extract(args.cache, args.out, args.debug_index), " evidence.json")
    except (
        OSError,
        ValueError,
        TypeError,
        KeyError,
        EOFError,
        tarfile.TarError,
        subprocess.CalledProcessError,
        zstandard.ZstdError,
    ) as exc:
        parser.error(str(exc))
