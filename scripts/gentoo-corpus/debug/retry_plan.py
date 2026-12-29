#!/usr/bin/env python3
"""Rank offline debug retry cohorts from verified release indexes. See retry-plan.md."""

import argparse
from collections import Counter, defaultdict
from hashlib import file_digest
import json
from pathlib import Path
import re
import tarfile

REVISION = "74401795299e7be1654b8dd0f72a8b41ab0f639e"
SOURCES = "d816a027f196fc4fa25e17e3fa50815deac0e394"
PILOT = "gentoo-debug/recovery-20261230/w001/part-01"
TREE = "57dec8dc002a965c647f8d7acd4ffb459e7a31fc"
DIGESTS = {
    "packages.parquet": "5a1cf236ec31604aab5a8f4d89249a40b5620f6223e36fd30e1b3c2541c05c51",
    "invocations.parquet": "0034a69853a423494e2bcf6a69b27b3cbd75790d293f93db39f4fdecb870fbd5",
    "runtime.parquet": "96809a1c395dac2c02c58aac39bca353dc8ef572342279cde1a078d97454d2ff",
    "objects.parquet": "0c82b5f1612d2baee71571449e0adca3f33c5931b1cc6d3ef267805f6fb9ee42",
    "configurations.parquet": "2f86eeb062d831007f9f3ba6cd129f72691986908936dfe891e9d452863756e1",
    "sources.parquet": "ced4198fb5053b630111b723e75ce6d7ec3384feeafb0659679c056392441e79",
    "recipes.json": "c842cfa9a3599b1e954270a4713819068e0d162410c5b137e50de150aa4b28f2",
    "base.tar": "856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843",
}


def flags(use):
    return " ".join(sorted(set(use.split())))


def identity(cpv, row):
    return (cpv, flags(row["USE"]), row["SLOT"], row.get("BINPKGMD5") or "",
            row.get("BUILD_TIME") or "")


def installed(path):
    records = defaultdict(dict)
    with tarfile.open(path, "r:") as archive:
        for entry in archive:
            match = re.fullmatch(r"(?:\./)?var/db/pkg/([^/]+/[^/]+)/(USE|SLOT|BINPKGMD5|BUILD_TIME)",
                                 entry.name)
            if match and entry.isfile():
                cpv, field = match.groups()
                records[cpv][field] = archive.extractfile(entry).read().decode().strip()
    if not records:
        raise ValueError("no installed metadata")
    return {identity(cpv, row) for cpv, row in records.items()}


def closure(target, snapshot, base):
    """Release dependencies are a flat installed snapshot including the target."""
    if not snapshot:
        raise ValueError("missing installed snapshot")
    rows = dict(snapshot)
    if len(rows) != len(snapshot) or target not in rows:
        raise ValueError("duplicate installed CPV or missing target")
    del rows[target]
    return tuple(sorted({identity(cpv, row) for cpv, row in rows.items()} - base))


def source_index(configs, archives):
    available = set(archives)
    return {(cpv, flags(use)) for cpv, use, files in configs
            if files is not None and all((cpv, file) in available for file in files)}


def evidence(dep, binaries, sources):
    cpv, use, slot, md5, build_time = dep
    matches = binaries.get(dep, set())
    choices = sorted(matches | {(kind, sha) for kind, sha in binaries.get((cpv, use), ())
                                if ("dependency", sha) not in matches})
    source = (cpv, use) in sources
    if any(kind == "dependency" for kind, digest in choices):
        status = "binary"
    elif choices:
        status = "alternative"
    elif source:
        status = "source-only"
    else:
        status = "missing"
    return dict(cpv=cpv, use=use, slot=slot, binpkgmd5=md5, build_time=build_time,
                status=status, binaries=choices, source=source)


def cohorts(groups, binaries, sources):
    demand = Counter()
    for deps, targets in groups.items():
        for dep in deps:
            demand[dep] += len(targets)
    index = {dep: i for i, dep in enumerate(sorted(demand))}
    catalog = [dict(evidence(dep, binaries, sources), targets=demand[dep]) for dep in index]
    result = []
    for deps, targets in groups.items():
        ids = [index[d] for d in deps]
        counts = Counter(catalog[i]["status"] for i in ids)
        if counts["missing"]:
            status = "blocked"
        elif counts["source-only"] or counts["alternative"]:
            status = "review"
        else:
            status = "binary" if ids else "base"
        targets.sort(key=lambda t: (-t["shipped"], t["seconds"], t["cpv"]))
        result.append(dict(status=status, dependencies=ids, counts=dict(counts),
                           targets=targets, shipped=sum(t["shipped"] for t in targets),
                           shared=sum(demand[d] - len(targets) for d in deps)))
    order = ["base", "binary", "review", "blocked"]
    result.sort(key=lambda g: (order.index(g["status"]), -len(g["targets"]), -g["shipped"],
                               len(g["dependencies"]), -g["shared"], g["targets"][0]["cpv"]))
    return catalog, result


def rows(db, query):
    result = db.execute(query)
    while batch := result.fetchmany(64):
        yield from batch


def plan(root, selected):
    import duckdb

    for name, digest in DIGESTS.items():
        with (root / name).open("rb") as stream:
            if file_digest(stream, "sha256").hexdigest() != digest:
                raise ValueError(f"digest mismatch: {name}")
    pilot = {r["cpv"] for r in json.loads((root / "recipes.json").read_text())}
    base = installed(root / "base.tar")
    with duckdb.connect(config={"threads": 2}) as db:
        for file in DIGESTS:
            if file.endswith(".parquet"):
                db.read_parquet(str(root / file)).create_view(Path(file).stem)
        archives = set(rows(db, "SELECT cpv, file FROM sources"))
        sources = source_index(rows(db, 'SELECT cpv, "use", files FROM configurations'), archives)
        shipped = dict(rows(db, """SELECT cpv, count(*) FROM invocations
            WHERE origin='full-build' AND role='shipped' AND exit=0 GROUP BY cpv"""))
        binaries = defaultdict(set)
        query = """SELECT r.cpv, p."use", r.target_binpkgs, r.dependencies,
                          r.equal_use_substitutions, r.base_sha256, p.dependencies
                   FROM runtime r JOIN packages p USING (cpv)"""
        for cpv, use, own, deps, substitutions, digest, snapshot in rows(db, query):
            if digest != DIGESTS["base.tar"]:
                raise ValueError("different runtime base")
            for sha in own:
                binaries[cpv, flags(use)].add(("target", sha))
            installed_rows = dict(json.loads(snapshot))
            for d in deps:
                name, enabled, sha = d["cpv"], flags(d["use"]), d["sha256"]
                dep = identity(name, installed_rows[name])
                if dep[1] != enabled:
                    raise ValueError(f"runtime USE mismatch: {name}")
                if name in substitutions:
                    binaries[name, enabled].add(("substitution", sha))
                else:
                    binaries[dep].add(("dependency", sha))
                    binaries[name, enabled].add(("other-build", sha))

        groups = defaultdict(list)
        excluded = {}
        unseen = set(selected)
        query = """SELECT cpv, "use", seconds, license, "restrict", deps_exit,
                          build_ok, tree_commit, dependencies FROM packages"""
        for cpv, use, seconds, license_text, restrict, code, ok, tree, raw in rows(db, query):
            if selected and cpv not in selected:
                continue
            unseen.discard(cpv)
            if cpv in pilot:
                excluded[cpv] = "pilot"
            elif code != 0 or not raw or raw == "[]":
                excluded[cpv] = "missing dependency snapshot or failed resolution"
            elif not ok or tree != TREE:
                excluded[cpv] = "failed build or wrong tree"
            elif cpv not in shipped:
                excluded[cpv] = "no successful shipped links"
            elif not license_text.strip() or set(re.findall(r"[\w-]+", restrict)) - {"test"}:
                excluded[cpv] = "restricted or missing license"
            elif (cpv, flags(use)) not in sources:
                excluded[cpv] = "missing target source configuration or archives"
            else:
                deps = closure(cpv, json.loads(raw), base)
                groups[deps].append(dict(cpv=cpv, use=flags(use), seconds=seconds,
                                         shipped=shipped[cpv]))
        excluded.update(dict.fromkeys(unseen, "unknown release CPV"))
        catalog, ranked = cohorts(groups, binaries, sources)
        needed = {sha for dep in catalog for _, sha in dep["binaries"]}
        objects = {sha: dict(pack=pack, offset=offset, stored_size=stored, size=size)
                   for sha, pack, offset, stored, size in rows(
                       db, 'SELECT sha256, pack, "offset", stored_size, size FROM objects')
                   if sha in needed}
        if needed - objects.keys():
            raise ValueError("binary absent from object index")
    return dict(revision=REVISION, sources_revision=SOURCES, pilot=PILOT, tree=TREE,
                inputs=DIGESTS, installed=len(base), excluded=excluded,
                dependencies=catalog, objects=objects, cohorts=ranked)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("cpv", nargs="*", help="exact retry candidates (default all release rows)")
    args = parser.parse_args()
    try:
        result = plan(args.root, set(args.cpv))
    except (OSError, ValueError, tarfile.TarError) as exc:
        parser.error(str(exc))
    print(json.dumps(result, sort_keys=True, allow_nan=False))


if __name__ == "__main__":
    main()
