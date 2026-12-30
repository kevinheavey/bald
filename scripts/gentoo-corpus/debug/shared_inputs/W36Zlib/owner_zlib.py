#!/usr/bin/env python3
"""Recover private sys-libs/zlib-1.4 review evidence offline. See README.md."""

import argparse
import json
import os
import subprocess
import sys
import tarfile
import tempfile
from collections import Counter, defaultdict
from pathlib import Path

import duckdb
import pyarrow as pa
import pyarrow.compute as pc
import pyarrow.parquet as pq
import zstandard

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import base_evidence as base
import case_duplicates
import role_evidence
import validate
import zlib_installed as installed
import zlib_sources as sources
from base_evidence import require, sha, verify
from shared_inputs.TerminalBase import terminal_base as terminal
from zlib_sources import CP, ZLIB

TARGET = "gentoo-debug/pilot-20261228/pilot"
TARGET_SUM = "da95896fd488a33fa2dae9f5931ec7c4f41e5b5b20e706f3f0bd957850923ee5"
INDEX_SUM = case_duplicates.DEBUG
PINS = validate.PINS
PACK = "data/pack-00000.tar"


def checked(folder, digest, names):
    verify(folder / "SHA256SUMS", digest)
    sums = validate.unique(
        s.split("  ", 1)[::-1] for s in (folder / "SHA256SUMS").read_text().splitlines()
    )
    for name in names:
        verify(folder / name, sums[name])
    return sums


def selected(folder, table):
    path = folder / (table + ".parquet")
    return pq.read_table(path, filters=[("cpv", "=", ZLIB)]).to_pylist()


def indexes(cache):
    """Anchor every selected file in the requested pilot or an independent pin."""
    pool, pilot, target = (cache / n for n in ("pool", "pilot", "target"))
    pins, recipes, read = base.public(pool)
    terminal.pilot(pilot, pins)
    for folder in (pilot, pool):
        metadata = validate.parse((folder / "provenance.json").read_bytes())
        metadata.pop("flags")
        require(metadata == PINS, f"{folder.name} provenance")
    shard = [
        "invocations.parquet",
        "packages.parquet",
        "sources.parquet",
        "licenses.parquet",
    ]
    checked(pilot, terminal.MANIFEST, shard)
    checked(pool, base.MANIFEST, shard + [PACK])
    checked(
        target,
        TARGET_SUM,
        shard
        + [
            PACK,
            "objects.parquet",
            "exclusions.parquet",
            "provenance.json",
            "recipes.json",
            "notices/zlib-1.4-LICENSE.txt",
        ],
    )
    # The earlier debug build cites older releases. Compare immutable bytes.
    old = validate.parse((target / "provenance.json").read_bytes())
    require(
        all(
            old[k] == PINS[k]
            for k in ("base_tar_sha256", "tree", "tree_archive_sha256")
        )
        and old["release_files"]["SHA256SUMS"] == PINS["release_files"]["SHA256SUMS"]
        and old["source_indexes"]["SHA256SUMS"]
        == PINS["release_files"]["src/SHA256SUMS"],
        "other debug target provenance",
    )
    files = PINS["release_files"]
    root = checked(
        cache / "root",
        files["SHA256SUMS"],
        [
            "packages.parquet",
            "licenses.parquet",
            "invocations.parquet",
            "objects.parquet",
            "runtime.parquet",
            "data/pack-00004.tar",
        ],
    )
    src = checked(
        cache / "src",
        files["src/SHA256SUMS"],
        [
            "sources.parquet",
            "configurations.parquet",
            "variants.parquet",
            "gentoo/licenses/ZLIB",
        ],
    )
    for name, digest in files.items():
        if not name.endswith("SHA256SUMS"):
            index = src if name.startswith("src/") else root
            require(index[name.removeprefix("src/")] == digest, f"provenance {name}")
    require(
        not any(
            selected(cache / "src", t)
            for t in ("configurations", "sources", "variants")
        )
        and not any(
            k.startswith(f"gentoo/{CP}/") or k.endswith("/" + sources.ARCHIVE)
            for k in src
        ),
        "unexpected source index hit",
    )

    require(
        not any(selected(pilot, t) for t in ("sources", "licenses", "packages"))
        and not any(ZLIB in r["owners"] for r in validate.table(pilot, "packages"))
        and not any(
            i["owner"] == ZLIB
            for r in validate.table(pilot, "invocations")
            for i in r["inputs"]
        ),
        "unexpected pilot zlib input",
    )
    recipe = recipes[ZLIB]
    [archive] = recipe["archives"]
    [example] = [r for r in terminal.inputs(read) if r["owner"] == ZLIB]
    [consumer] = [
        r["cpv"] for r in validate.table(pool, "packages") if ZLIB in r["owners"]
    ]
    [case] = [
        r
        for r in validate.table(pool, "invocations")
        if r["case_id"] == example["case_id"]
    ]
    require(case["cpv"] == consumer and case["exit"] == 0, "sibling consumer")
    example.update(cpv=consumer, role=case["role"], output=case["output"])
    for folder in (pool, target):
        require(
            selected(folder, "sources") == [dict(archive, cpv=ZLIB, license="ZLIB")],
            "different debug archive",
        )
    for folder in (pool, target, cache / "root"):
        uses = ["input"] if folder == pool else ["input", "runtime", "target"]
        require(
            selected(folder, "licenses")
            == [
                {
                    "cpv": ZLIB,
                    "license": "ZLIB",
                    "uses": uses,
                    "license_variants": ["ZLIB"],
                }
            ],
            "license row",
        )
    earlier = {"release": old["release"], "sources": old["source_release"]}
    return recipe, example, src, earlier


def debug_paths(directory):
    paths = sorted(directory.glob("gentoo-debug/**/invocations.parquet"), key=str)
    # Use the same sorted digest lines as case_duplicates.pinned. The release
    # index lives in cache/root here and was checked against its own manifest.
    manifest = "".join(
        sorted(
            f"{validate.file_hash(p)}  {p.relative_to(directory).as_posix()}\n"
            for p in paths
        )
    )
    require(
        len(paths) == 399 and sha(manifest.encode()) == INDEX_SUM,
        "debug index inventory",
    )
    return paths


def public_ids(rows):
    """A projected invocation can differ from its original capture. Retain both IDs."""
    wanted = defaultdict(set)
    for filename, _, cid, *_ in rows:
        wanted[filename].add(cid)
    ids = {}
    for filename, cases in wanted.items():
        for record in case_duplicates.rows(Path(filename)):
            if record["case_id"] in cases:
                item = case_duplicates.evidence(record, public=True)
                key = item["published"]
                require(key not in ids, f"repeated debug case {key}")
                ids[key] = item["canonical"]
    require(len(ids) == sum(map(len, wanted.values())), "missing debug cases")
    return ids


def references(cache, example, out):
    """Count occurrences, including aliases within one case. Keep the two populations separate."""
    directory = cache / "index/kheavey/gentoo-linker-corpus" / terminal.REV
    populations = {
        "release": [cache / "root/invocations.parquet"],
        "debug": debug_paths(directory),
    }
    query = """
        SELECT filename, cpv, case_id, role, origin, exit, idx, item
        FROM (SELECT filename, cpv, case_id, role, origin, exit,
                     generate_subscripts(inputs, 1) - 1 AS idx, unnest(inputs) AS item
              FROM read_parquet(?, filename=true, union_by_name=true))
        WHERE cpv <> ? AND (item.owner = ? OR item.sha256 = ?)
        ORDER BY filename, cpv, case_id, idx
    """
    aliases, summary, users = {}, {}, set()
    log = out / "references.jsonl"
    with log.open("x") as stream, duckdb.connect(config={"threads": 3}) as db:
        for label, paths in populations.items():
            rows = db.execute(
                query, [[str(p) for p in paths], ZLIB, ZLIB, example["sha256"]]
            ).fetchall()
            ids = public_ids(rows) if label == "debug" else {}
            cases, consumers, parts = set(), set(), set()
            roles, origins = Counter(), Counter()
            failed = 0
            for filename, cpv, cid, role, origin, status, index, item in rows:
                require(
                    all(
                        item[k] == example[k]
                        for k in ("owner", "sha256", "size", "real_path")
                    )
                    and item["response_file"] is False,
                    "inconsistent public libz input",
                )
                path = item["path"]
                links = validate.parse(item["symlinks"])
                alias = aliases.setdefault(
                    path,
                    {
                        "path": path,
                        "symlinks": links,
                        "release_count": 0,
                        "debug_count": 0,
                    },
                )
                require(alias["symlinks"] == links, "conflicting public links")
                alias[label + "_count"] += 1
                part = (
                    Path(filename).parent.relative_to(directory).as_posix()
                    if label == "debug"
                    else "."
                )
                cases.add(cid)
                consumers.add(cpv)
                parts.add(part)
                roles[role] += 1
                origins[origin] += 1
                failed += status != 0
                entry = {
                    "part": part,
                    "cpv": cpv,
                    "case_id": cid,
                    "role": role,
                    "origin": origin,
                    "exit": status,
                    "index": index,
                    "path": path,
                }
                if label == "debug":
                    entry["recomputed_case_id"] = ids[cid]
                print(json.dumps(entry, sort_keys=True), file=stream)
            summary[label] = {
                "inputs": len(rows),
                "cases": len(cases),
                "consumers": len(consumers),
                "parts": len(parts),
                "roles": roles,
                "origins": origins,
                "failed": failed,
            }
            if label == "release":
                users = consumers
            else:
                example["recomputed_case_id"] = ids[example["case_id"]]
                summary[label]["id_mismatches"] = sum(k != v for k, v in ids.items())
    require(
        aliases[example["path"]]["symlinks"] == example["symlinks"], "sibling alias"
    )
    summary["sha256"] = validate.file_hash(log)
    return [aliases[k] for k in sorted(aliases)], summary, users


def dependency_snapshots(root, users, flags):
    expected = {k: flags[k] for k in ("USE", "SLOT", "BUILD_TIME", "BINPKGMD5")}
    wanted = pa.array(sorted(users))
    found = set()
    for batch in pq.ParquetFile(root / "packages.parquet").iter_batches(
        columns=["cpv", "dependencies"], batch_size=64
    ):
        for row in batch.filter(
            pc.is_in(batch.column(0), value_set=wanted)
        ).to_pylist():
            dep = [v for k, v in validate.parse(row["dependencies"]) if k == ZLIB]
            require(
                dep == [expected] and row["cpv"] not in found,
                "release dependency mismatch",
            )
            found.add(row["cpv"])
    require(found == users, "missing package snapshots")
    return len(found)


def base_role(cache, recipe, files, example, aliases, users, objects, packs):
    shared = objects[example["sha256"]]
    require(
        shared["shared"]
        and shared["packages"] == len(users)
        and shared["size"] == example["size"],
        "object index",
    )
    raw = installed.unpack(shared, packs)
    sibling = validate.index(validate.table(cache / "pool", "objects"), "sha256")[
        example["sha256"]
    ]
    require(
        sibling["release_match"]
        and installed.unpack(sibling, {PACK: (0, (cache / "pool" / PACK).read_bytes())})
        == raw,
        "sibling object bytes",
    )
    base_row = objects[PINS["base_tar_sha256"]]
    require(
        base_row["size"] == (cache / "base.tar").stat().st_size
        and base_row["pack"] == "data/pack-00004.tar",
        "base object index",
    )
    with tarfile.open(cache / "root" / base_row["pack"], "r:") as tar:
        [member] = tar.getmembers()
        require(
            member.isfile()
            and member.name == base_row["sha256"] + ".zst"
            and member.offset_data == base_row["offset"]
            and member.size == base_row["stored_size"],
            "base archive member",
        )
    system = installed.installed(cache / "base.tar", recipe, files, raw, aliases)
    flags = system["flags"]
    system.update(
        object=shared,
        base_object=base_row,
        matching_snapshots=dependency_snapshots(cache / "root", users, flags),
    )
    return system


def role_checks(cache, recipe, files, example, aliases, users):
    root, target = cache / "root", cache / "target"
    [package] = selected(root, "packages")
    del package["dependencies"]
    [debug] = selected(target, "packages")
    [runtime] = selected(root, "runtime")
    [placement] = runtime["outputs"]
    [gpkg] = runtime["target_binpkgs"]
    require(
        runtime["base_sha256"] == PINS["base_tar_sha256"]
        and placement["path"] == installed.LIB
        and not runtime["unpublished_outputs"],
        "target placement",
    )
    release_rows = selected(root, "invocations")
    [link] = [r for r in release_rows if r["role"] == "shipped"]
    debug_rows = selected(target, "invocations")
    [other] = [r for r in debug_rows if r["output"] == link["output"]]
    require(
        link["case_id"] == placement["case_id"]
        and link["output"] == "libz.so.1.4"
        and link["flavor"] == "lld"
        and other["flavor"] == "bfd"
        and all(
            r["exit"] == 0 and r["output_kind"] == "dyn" and "-shared" in r["args"]
            for r in (link, other)
        ),
        "target library links",
    )
    needed = [gpkg, example["sha256"], runtime["base_sha256"]]
    needed.extend(
        i["sha256"]
        for row in release_rows
        for i in row["inputs"]
        if i["path"].endswith((".lo", "zlib.map", "libz.a", link["output"]))
    )
    rows = pq.read_table(root / "objects.parquet", filters=[("sha256", "in", needed)])
    objects = validate.index(rows.to_pylist(), "sha256")
    packs = installed.slices(cache)
    system = base_role(cache, recipe, files, example, aliases, users, objects, packs)
    flags = system["flags"]
    require(not objects[gpkg]["shared"], "unexpected shared GPKG")
    meta, image = installed.binary_package(installed.unpack(objects[gpkg], packs))
    binary = installed.image_info(meta, image, recipe, files, False)
    require(
        binary["repo_revisions"] == {"gentoo": PINS["tree"]}
        and binary["library"]["build_id"] == link["output_build_id"]
        and binary["library"]["sha256"] != system["library"]["sha256"],
        "release binary identity",
    )
    for k in ("USE", "IUSE", "CFLAGS", "CXXFLAGS", "LDFLAGS", "SLOT", "LICENSE"):
        require(flags[k] == binary["flags"][k] == package[k.lower()], f"release {k}")
    require(
        all(
            r["build_ok"]
            and r["cp"] == CP
            and r["tree_commit"] == PINS["tree"]
            and r["restrict"] == ""
            and r["license"] == "ZLIB"
            and r["use"] == flags["USE"]
            for r in (package, debug)
        )
        and debug["cflags"] == debug["cxxflags"] == "-O0 -g -pipe"
        and debug["source_sha256"] == recipe["archives"][0]["sha256"]
        and debug["ebuild_sha256"] == recipe["ebuild_sha256"],
        "target package metadata",
    )
    binary.update(
        object=objects[gpkg],
        placement=placement,
        package=package,
        inputs=installed.link_objects(link, objects, packs, files),
    )
    binary["link_roles"] = Counter(r["role"] for r in release_rows)
    binary["build_uses"] = installed.build_uses(
        release_rows, link, objects, packs, files, image
    )
    debug["excluded_roles"] = Counter(r["role"] for r in selected(target, "exclusions"))
    debug_objects = validate.index(validate.table(target, "objects"), "sha256")
    debug_pack = {PACK: (0, (target / PACK).read_bytes())}
    debug["inputs"] = installed.link_objects(
        other, debug_objects, debug_pack, files, debug=True
    )
    debug["build_uses"] = installed.build_uses(
        debug_rows, other, debug_objects, debug_pack, files
    )
    index = role_evidence.release_index(
        release_rows, {ZLIB: {r["output"] for r in debug_rows}}
    )
    debug["role_hints"] = [
        dict(
            role_evidence.suggest(
                {k: row[k] for k in role_evidence.COLUMNS}, index, {}
            ),
            recorded_role=row["role"],
        )
        for row in debug_rows
    ]
    for record, info in ((link, binary), (other, debug)):
        info["link"] = {
            k: record[k]
            for k in (
                "case_id",
                "role",
                "output",
                "flavor",
                "output_sha256",
                "output_size",
                "output_build_id",
            )
        }
    return {"base": system, "release_target": binary, "debug_target": debug}


def extract(cache, out):
    require(not os.path.lexists(out), "output must be new")
    cache = cache.resolve(strict=True)
    recipe, example, src, earlier = indexes(cache)
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        stage = Path(tmp) / "stage"
        # Reuse the installed-owner extractor with only zlib. Do not stage
        # TerminalBase's second owner or require its 84 unrelated archives.
        digest = base.stage(
            argparse.Namespace(
                owner=[ZLIB],
                public_part=cache / "pool",
                base_tar=cache / "base.tar",
                source_index=cache / "src/sources.parquet",
                distfiles=cache / "dist",
                out=stage,
            )
        )
        original = stage / "base-evidence.json"
        report = validate.parse(original.read_bytes())
        original.unlink()
        owner = report["owners"][ZLIB]
        tree, evidence = sources.source_tree(cache, recipe, src)
        evidence["verification"] = sources.signature(cache, tree, tmp)
        files = sources.source_members(cache / "dist" / sources.ARCHIVE)
        evidence["install_rules"] = sources.install_rules(tree, files)
        evidence["patched_sha256"] = sources.patch_check(tmp, files, tree)
        evidence["index_rows"] = {"sources": 0, "configurations": 0, "variants": 0}
        evidence["members"] = {k: sha(v) for k, v in files.items()}
        require(
            (cache / "src/gentoo/licenses/ZLIB").read_bytes()
            == (stage / "notices/ZLIB.txt").read_bytes()
            and (cache / "target/notices/zlib-1.4-LICENSE.txt").read_bytes()
            == files["LICENSE"],
            "license text mismatch",
        )
        owner["archive_sha256"] = evidence["archive"]["sha256"]
        evidence["related_notices"] = sources.attribution(files, stage, owner)
        aliases, counts, users = references(cache, example, stage)
        roles = role_checks(cache, recipe, files, example, aliases, users)
        report.update(
            revision=terminal.REV,
            part=terminal.POOL,
            pilot=terminal.PILOT,
            pilot_manifest_sha256=terminal.MANIFEST,
            pilot_inputs=[],
            pool_input=example,
            debug_target_part=TARGET,
            debug_target_manifest_sha256=TARGET_SUM,
            debug_target_revisions=earlier,
            debug_indexes_sha256=INDEX_SUM,
            pins=PINS,
            source=evidence,
            aliases=aliases,
            references=counts,
            reference=roles,
            packages={},
            gaps=[
                "No zlib owner or target in the requested pilot. The sibling is a separate case.",
                "Some published IDs differ from public row recomputations. Use fresh private drafts.",
                "No zlib row in the source release. DIST bytes were verified against Gentoo.",
                "Empty saved RESTRICT. Both installed metadata sets lack a RESTRICT member.",
                "Base REPO_REVISIONS is empty. Historical patch and eclass bytes are unproven.",
                "Signature uses legacy DSA/SHA-1. Trust is limited to the pinned Gentoo key.",
                "No rebuild, replay, exhaustive attribution or rights determination.",
                "Roles refer to public links only. Package snapshots describe full builds only.",
                "Two release spellings traverse GCC 15, absent in this base. Excluded from binding.",
            ],
        )
        (stage / "evidence.json").write_text(
            json.dumps(report, indent=2, sort_keys=True) + "\n"
        )
        for path in [stage, *stage.rglob("*")]:
            path.chmod(0o700 if path.is_dir() else 0o600)
        require(not os.path.lexists(out), "destination exists")
        stage.rename(out)
    return digest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    old = os.umask(0o077)
    try:
        print(extract(args.cache, args.out))
    except (
        OSError,
        ValueError,
        KeyError,
        EOFError,
        TypeError,
        tarfile.TarError,
        duckdb.Error,
        zstandard.ZstdError,
        subprocess.CalledProcessError,
    ) as exc:
        parser.error(str(exc))
    finally:
        os.umask(old)


if __name__ == "__main__":
    main()
