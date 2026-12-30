#!/usr/bin/env python3
"""Recover private libpsl evidence. Offline unless --fetch is explicitly supplied."""

import argparse
import json
import os
import subprocess
import sys
import tarfile
import tempfile
from collections import Counter
from pathlib import Path

import duckdb
import pyarrow.parquet as pq
import zstandard
from elftools.common.exceptions import ELFError

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import case_duplicates
import psl_installed as installed
import psl_sources as source
from base_evidence import require, sha, verify
from psl_installed import LIB, REAL, SHARED, TOOL
from psl_sources import CP, CPV, EBUILD, PF
from retry_plan import PILOT, REVISION, SOURCES, TREE
from review_notices import decode, unique
from shared_inputs.Flex import recover_flex as flex
from validate import PINS, ROOT_LINKS, decode_member

EARLIER = "gentoo-debug/wave-20261228-b/g01/"
EARLIER_SUMS = "58aabc1f81960e0f38a7e84f45979e18f90246020aeb88bf8bc25b41194e3061"
EXAMPLES = "gentoo-debug/recovery-20261229/w037/part-03/"
EXAMPLE_SUMS = "e5f0c3704700a8b1b693ca5c46402988d1cc38deaf16332040880ed833103672"
BASE = PINS["base_tar_sha256"]


def supplement(release, part, pin, names):
    """Authenticate additional public examples separately from the pilot."""
    sums = release.file(flex.ROOT, part + "SHA256SUMS", pin)
    hashes = unique(s.split("  ", 1)[::-1] for s in sums.read_text().splitlines())
    return [release.file(flex.ROOT, part + n, hashes[n]) for n in names]


def provenance(release):
    pins = decode(release.file(flex.PILOT, "provenance.json").read_bytes())
    require(
        all(pins[k] == v for k, v in PINS.items())
        and pins["tree"] == TREE
        and pins["sources"] == SOURCES
        and flex.PILOT == flex.ROOT + PILOT + "/"
        and flex.ROOT.endswith("/" + REVISION + "/"),
        "pilot provenance mismatch",
    )
    require(
        decode(release.file(flex.PILOT, "root-symlinks.json").read_bytes()) == ROOT_LINKS,
        "unexpected pilot root links",
    )
    for key, digest in pins["release_files"].items():
        base = flex.SOURCE if key.startswith("src/") else flex.ROOT
        name = key.removeprefix("src/")
        expected = flex.MANIFESTS[base] if name == "SHA256SUMS" else release.hashes[base][name]
        require(digest == expected, f"pilot pin mismatch: {key}")
    for name in ("recipes.json", "base-recipes.json"):
        rows = decode(release.file(flex.PILOT, name).read_bytes())
        require(all(r["cpv"] != CPV for r in rows), f"unexpected pilot {name}")
    for name in ("packages", "licenses", "sources", "objects"):
        rows = pq.read_table(release.file(flex.PILOT, name + ".parquet")).to_pylist()
        require(
            all(
                r.get("cpv") != CPV and CPV not in r.get("owners", []) and r.get("sha256") != SHARED
                for r in rows
            ),
            f"pilot {name} overlap",
        )
    cases = pq.read_table(release.file(flex.PILOT, "invocations.parquet")).to_pylist()
    require(
        len(cases) == 2
        and all(
            c["cpv"] != CPV
            and not any(i["owner"] == CPV or i["sha256"] == SHARED for i in c["inputs"])
            for c in cases
        ),
        "unexpected pilot input",
    )
    return dict(
        revision=REVISION,
        pilot=PILOT,
        pilot_cases=[c["case_id"] for c in cases],
        pilot_matches=0,
        pilot_provenance_sha256=release.hashes[flex.PILOT]["provenance.json"],
        manifests=flex.MANIFESTS
        | {flex.ROOT + EARLIER: EARLIER_SUMS, flex.ROOT + EXAMPLES: EXAMPLE_SUMS},
        release=pins["release"],
        tree=TREE,
        tree_archive_sha256=pins["tree_archive_sha256"],
        sources=SOURCES,
        base_tar_sha256=BASE,
        release_files=pins["release_files"]
        | {
            "runtime.parquet": release.hashes[flex.ROOT]["runtime.parquet"],
            "src/variants.parquet": release.hashes[flex.SOURCE]["variants.parquet"],
        },
    )


def observed(item):
    require(
        item["owner"] == CPV
        and item["sha256"] == SHARED
        and item["real_path"] == REAL
        and item["response_file"] is False,
        "wrong shared input identity",
    )
    return dict(
        path=item["path"],
        real_path=REAL,
        owner=CPV,
        response_file=False,
        sha256=SHARED,
        size=item["size"],
        symlinks=decode(item["symlinks"]),
    )


def observations(release):
    rows = release.rows(
        flex.ROOT,
        "invocations",
        """
        SELECT cpv, case_id, role, origin, exit, i
        FROM (SELECT cpv, case_id, role, origin, exit, unnest(inputs) AS i FROM read_parquet(?))
        WHERE i.owner = ? OR i.sha256 = ?
    """,
        [CPV, SHARED],
    )
    cases, aliases = {}, {}
    for cpv, case, role, origin, status, item in rows:
        obs = observed(item)
        path = obs["path"]
        require(
            case not in cases and cpv != CPV and aliases.setdefault(path, obs) == obs,
            f"ambiguous shared use: {case}",
        )
        cases[case] = dict(cpv=cpv, role=role, origin=origin, exit=status, path=path)
    require(aliases.keys() == {LIB, LIB + ".5"}, "release aliases")

    # Preserve two literal spellings found only in debug indexes. Do not normalize.
    (index,) = supplement(release, EXAMPLES, EXAMPLE_SUMS, ["invocations.parquet"])
    extra = {}
    for row in pq.read_table(index, columns=["cpv", "case_id", "inputs"]).to_pylist():
        for item in row["inputs"]:
            if item["owner"] == CPV or item["sha256"] == SHARED:
                obs = observed(item)
                path = obs["path"]
                require(aliases.setdefault(path, obs) == obs, "conflicting alias")
                if path not in (LIB, LIB + ".5"):
                    extra[path] = dict(cpv=row["cpv"], case_id=row["case_id"])
    require(
        extra.keys() == {"/usr/lib64//libpsl.so.5", "/usr/lib64////libpsl.so.5"},
        "unexpected debug spellings",
    )
    return cases, aliases, extra


def debug_references(root, aliases):
    """Optional all-shard audit. Never substitute public IDs for private record hashes."""
    _, *paths = case_duplicates.pinned(root)
    result = {}
    query = """
        SELECT filename, cpv, case_id, role, argv0, args, env, cwd, inputs
        FROM read_parquet(?, filename=true, union_by_name=true)
        WHERE cpv = ? OR list_contains(list_transform(inputs, lambda i: i.owner), ?)
                      OR list_contains(list_transform(inputs, lambda i: i.sha256), ?)
    """
    for filename, cpv, case, role, argv0, args, env, cwd, inputs in duckdb.execute(
        query, [[str(p) for p in paths], CPV, CPV, SHARED]
    ).fetchall():
        hits = [observed(i) for i in inputs if i["owner"] == CPV or i["sha256"] == SHARED]
        require(
            cpv != CPV
            and case not in result
            and len(hits) == 1
            and aliases.get(hits[0]["path"]) == hits[0],
            f"unexpected debug observation {case}",
        )
        record = dict(
            cpv=cpv, case_id=case, argv0=argv0, args=args, env=env, cwd=cwd, inputs=inputs
        )
        result[case] = dict(
            cpv=cpv,
            part=Path(filename).parent.relative_to(root).as_posix(),
            path=hits[0]["path"],
            published_role=role,
            canonical=case_duplicates.evidence(record, True)["canonical"],
        )
    return dict(
        revision=REVISION,
        indexes_sha256=case_duplicates.DEBUG,
        parts=len(paths),
        cases=result,
        review_required=True,
    )


def packages(release, consumers):
    (terms,) = pq.read_table(
        release.file(flex.ROOT, "licenses.parquet"), filters=[("cpv", "=", CPV)]
    ).to_pylist()
    require(
        terms["license"] == "MIT"
        and terms["license_variants"] == ["MIT"]
        and terms["uses"] == ["input", "runtime", "target"],
        "license inventory mismatch",
    )
    keys = consumers | {CPV}
    path = release.file(flex.ROOT, "packages.parquet")
    rows = pq.read_table(path, filters=[("cpv", "in", sorted(keys))]).to_pylist()
    index = unique((row["cpv"], row) for row in rows)
    require(
        index.keys() == keys and all(r["tree_commit"] == TREE for r in rows), "release packages"
    )
    snapshots = {key: unique(decode(r.pop("dependencies")))[CPV] for key, r in index.items()}
    package = index[CPV]
    require(
        package["cp"] == CP
        and package["build_ok"]
        and package["lld_exit"] == 0
        and package["keyword"] == "amd64"
        and package["slot"] == "0"
        and package["license"] == "MIT"
        and package["restrict"] == "test"
        and package["use"] == "abi_x86_64 amd64 elibc_glibc idn kernel_linux",
        "release target configuration",
    )
    return package, terms, snapshots


def shipped(release):
    (runtime,) = pq.read_table(
        release.file(flex.ROOT, "runtime.parquet"),
        filters=[("cpv", "=", CPV)],
        columns=["base_sha256", "target_binpkgs", "outputs"],
    ).to_pylist()
    (gpkg,) = runtime["target_binpkgs"]
    outputs = unique((o["path"], o["case_id"]) for o in runtime["outputs"])
    columns = [
        "case_id",
        "origin",
        "role",
        "cwd",
        "output",
        "exit",
        "output_kind",
        "machine",
        "output_sha256",
        "output_size",
        "output_build_id",
        "inputs",
        "flavor",
        "replay_status",
    ]
    rows = pq.read_table(
        release.file(flex.ROOT, "invocations.parquet"), columns=columns, filters=[("cpv", "=", CPV)]
    ).to_pylist()
    links = unique((r["case_id"], r) for r in rows if r["role"] == "shipped")
    require(
        runtime["base_sha256"] == BASE
        and outputs.keys() == {REAL, TOOL}
        and set(outputs.values()) == links.keys(),
        "runtime output mapping",
    )
    mapped = {k: links[v] for k, v in outputs.items()}
    for path, name in ((REAL, "src/" + Path(REAL).name), (TOOL, "tools/psl")):
        row = mapped[path]
        require(
            row["origin"] == "full-build"
            and row["flavor"] == "lld"
            and row["exit"] == 0
            and row["machine"] == "x86-64"
            and row["output_kind"] == "dyn"
            and row["output"] == name
            and row["replay_status"] == "identical"
            and row["cwd"] == f"/var/tmp/portage/{CPV}/work/{PF}-abi_x86_64.amd64",
            f"release link mismatch: {path}",
        )
    return gpkg, mapped, Counter(r["role"] for r in rows)


def base_tar(release, row):
    pack = release.file(flex.ROOT, "data/pack-00004.tar")
    dest = release.cache / "base.tar"
    with tarfile.open(pack, "r:") as tar:
        (entry,) = tar.getmembers()
        require(
            entry.isfile()
            and entry.name == BASE + ".zst"
            and row["pack"] == "data/pack-00004.tar"
            and entry.offset_data == row["offset"]
            and entry.size == row["stored_size"],
            "base pack coordinates",
        )
        if not dest.exists() and not release.offline:
            with tempfile.TemporaryDirectory(dir=release.cache) as tmp:
                temp = Path(tmp) / dest.name
                with temp.open("wb") as stream:
                    zstandard.ZstdDecompressor().copy_stream(tar.extractfile(entry), stream)
                verify(temp, BASE)
                temp.replace(dest)
    verify(dest, BASE)
    require(dest.stat().st_size == row["size"], "wrong base size")
    return dest


def objects(release, gpkg, links, consumers):
    wanted = {
        item["sha256"] for row in links.values() for item in row["inputs"] if not item["owner"]
    }
    wanted.update((BASE, SHARED, gpkg))
    rows = pq.read_table(
        release.file(flex.ROOT, "objects.parquet"), filters=[("sha256", "in", sorted(wanted))]
    ).to_pylist()
    index = unique((r["sha256"], r) for r in rows)
    require(
        index.keys() == wanted
        and index[SHARED]["packages"] == len(consumers)
        and all(row["shared"] == (key in {BASE, SHARED}) for key, row in index.items()),
        "unexpected object coverage",
    )
    blobs = {}
    for key in sorted(wanted - {BASE}):
        row = index[key]
        release.verify_object(key, row["size"], row["pack"], row["offset"], row["stored_size"])
        data = (release.cache / (key + ".zst")).read_bytes()
        raw = decode_member(data, row["size"])
        require(len(raw) == row["size"] and sha(raw) == key, f"object mismatch: {key}")
        blobs[key] = raw
    return index, blobs, base_tar(release, index[BASE])


def check_snapshots(snapshots, base, target):
    for key, snapshot in snapshots.items():
        fields = (target if key == CPV else base)["fields"]
        expected = {k: fields.get(k) for k in ("BUILD_TIME", "BINPKGMD5", "SLOT", "USE")}
        require(snapshot == expected, f"full-build dependency identity mismatch for {key}")


def write(path, obj):
    data = (json.dumps(obj, indent=2, sort_keys=True) + "\n").encode()
    path.write_bytes(data)
    return sha(data)


def recover(release, out, indexes):
    pins = provenance(release)
    earlier, notice = supplement(
        release, EARLIER, EARLIER_SUMS, ["base-recipes.json", "notices/" + PF + ".txt"]
    )
    (prior,) = [r for r in decode(earlier.read_bytes()) if r["cpv"] == CPV]
    pins.update(earlier_recipe_file_sha256=earlier.name, earlier_notice_sha256=notice.name)
    cases, aliases, extra = observations(release)
    consumers = {r["cpv"] for r in cases.values()}
    package, terms, snapshots = packages(release, consumers)
    gpkg, links, roles = shipped(release)
    index, blobs, tar = objects(release, gpkg, links, consumers)
    raw, image, repo = installed.base_files(tar, aliases, blobs[SHARED])
    metadata, target_image = installed.target_files(blobs[gpkg])
    inherited = raw["INHERITED"].decode().strip()
    require(metadata["INHERITED"].decode().strip() == inherited, "inherited eclasses differ")
    src, original, credit = source.sources(release, out, repo, inherited)
    suffixes = source.suffix_data(original)
    src["suffix_data"] = dict(size=len(suffixes[0]), sha256=sha(suffixes[0]), list_sha1=suffixes[1])
    ebuild = repo[CP + "/" + EBUILD]
    base = installed.installation(raw, image, original, suffixes, package, ebuild, True)
    target = installed.installation(
        metadata, target_image, original, suffixes, package, ebuild, False
    )
    require(
        image.keys() == target_image.keys()
        and {p for p in image if image[p] != target_image[p]} == {REAL, TOOL},
        "unexpected differences between installations",
    )
    check_snapshots(snapshots, base, target)
    target.update(installed.release_units(links, blobs, target, original, suffixes))
    target.update(gpkg_sha256=gpkg, role_counts=roles, links={})
    for path, row in links.items():
        require(row["output_build_id"] == target["elf"][path]["build_id"], f"build ID: {path}")
        target["links"][path] = {k: v for k, v in row.items() if k != "inputs"}
    recipe = installed.recipe(raw, prior, src["archive"])
    recipe_sha = write(out / "base-recipes.json", [recipe])
    refs_sha = write(out / "references.json", cases)
    if indexes:
        write(out / "debug-references.json", debug_references(indexes, aliases))
    owner = source.notices(release, out, original, credit, notice.read_bytes())
    return write(
        out / "evidence.json",
        dict(
            owners={CPV: owner},
            packages={},
            review_required=True,
            provenance=pins,
            source=src,
            base_recipes_sha256=recipe_sha,
            references_sha256=refs_sha,
            objects=index,
            release_package=package,
            release_license=terms,
            release_target=target,
            installed=base,
            full_build_snapshots=snapshots,
            inputs=dict(
                sha256=SHARED,
                aliases=aliases,
                additional_debug_examples=extra,
                cases=len(cases),
                consumers=len(consumers),
                paths=Counter(c["path"] for c in cases.values()),
                roles=Counter(c["role"] for c in cases.values()),
                origins=Counter(c["origin"] for c in cases.values()),
                failed=sum(c["exit"] != 0 for c in cases.values()),
            ),
            limitations=[
                "The pilot supplies provenance only. Release roles do not decide debug roles.",
                "The installed ebuild matches but the base has no historical repository revision. "
                "Release eclasses and full-build snapshots cannot identify a private installation.",
                "No rebuild or signature verification. The tool link output is known only by metadata. "
                "The GPKG build IDs match the two shipped links. The base has different build IDs.",
                "The tagged files corroborate the release. Generated files and build inputs need separate review.",
                "Only individual object ranges were checked outside the verified base pack. "
                "No private capture, replay, privacy scan or redistribution clearance is implied.",
            ],
        ),
    )


def extract(cache, out, fetch=False, indexes=None):
    require(not out.exists() and not out.is_symlink(), "supply a new private output directory")
    require(fetch or cache.is_dir(), "missing offline cache")
    release = flex.Release(cache, offline=not fetch)
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        stage = Path(tmp) / "review"
        stage.mkdir(mode=0o700)
        digest = recover(release, stage, indexes)
        stage.rename(out)
    return digest


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--fetch", action="store_true", help="fill missing public cache entries")
    parser.add_argument(
        "--indexes", type=Path, help="also audit the 399 local debug invocation indexes"
    )
    args = parser.parse_args()
    os.umask(0o077)
    duckdb.execute("SET threads=3")
    try:
        print(extract(**vars(args)))
    except (
        OSError,
        EOFError,
        KeyError,
        TypeError,
        ValueError,
        subprocess.CalledProcessError,
        tarfile.TarError,
        ELFError,
        duckdb.Error,
        zstandard.ZstdError,
    ) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
