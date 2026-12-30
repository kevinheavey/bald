"""Recover private libmnl evidence offline from the files in fetch.sh."""

import argparse
import json
import sys
import tarfile
from collections import Counter
from pathlib import Path

import pyarrow.compute as pc
import pyarrow.parquet as pq
import zstandard

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import case_duplicates
import role_evidence
from mnl_installed import (
    LINKS,
    RANGES,
    REAL,
    SHARED,
    SONAME,
    consumer_packages,
    direct_objects,
    installations,
    member,
    ranges,
    version_map,
)
from mnl_sources import (
    CPV,
    PF,
    SCRIPT,
    UNITS,
    check_cache,
    notices,
    parse,
    require,
    rows,
    sha,
    sources,
    unique,
    validate,
)

CONSUMER = "sys-apps/ethtool-7.2"
CASE = "1b02308753b7531712a354b8"
COLUMNS = [
    "cpv",
    "case_id",
    "role",
    "origin",
    "exit",
    "flavor",
    "output",
    "cwd",
    "output_kind",
    "output_build_id",
]


def occurrences(path):
    """Scan by CPV and independently by content. Keep literal paths and input ordinals."""
    for batch in pq.ParquetFile(path).iter_batches(2048, columns=[*COLUMNS, "inputs"]):
        groups = batch.column("inputs")
        items = groups.flatten()
        match = pc.or_kleene(
            pc.equal(items.field("owner"), CPV), pc.equal(items.field("sha256"), SHARED)
        )
        positions = pc.indices_nonzero(match)
        if not len(positions):
            continue
        parents = groups.value_parent_indices().take(positions)
        for i, j in zip(parents.to_pylist(), positions.to_pylist(), strict=True):
            case = {key: batch.column(key)[i].as_py() for key in COLUMNS}
            item = items[j].as_py()
            require(
                item["owner"] == CPV
                and item["sha256"] == SHARED
                and case["cpv"] != CPV
                and item["real_path"] == REAL
                and item["response_file"] is False,
                "input identity",
            )
            alias = {
                "path": item["path"],
                "symlinks": parse(item["symlinks"]),
                "response_file": False,
            }
            yield dict(**case, index=j - groups.offsets[i].as_py(), size=item["size"], alias=alias)


def references(root, obj):
    links = list(occurrences(root / "invocations.parquet"))
    aliases = {row["alias"]["path"]: row["alias"] for row in links}
    consumers = sorted({row["cpv"] for row in links})
    require(
        len(consumers) == obj["packages"] == 23
        and len(links) == 126
        and len({r["case_id"] for r in links}) == len(links)
        and set(LINKS) <= aliases.keys()
        and len(aliases) == 3,
        "release consumer coverage",
    )
    for row in links:
        alias = row.pop("alias")
        row["path"] = alias["path"]
        require(row["size"] == obj["size"] and alias == aliases[row["path"]], "input mismatch")
    return dict(
        owner=CPV,
        installed_path=REAL,
        **obj,
        aliases=list(aliases.values()),
        roles=Counter(r["role"] for r in links),
        exits=Counter(r["exit"] for r in links),
        paths=Counter(r["path"] for r in links),
        origins=Counter(r["origin"] for r in links),
        cases=links,
        consumers=consumers,
    )


def check_dependencies(root, consumers, flags):
    # These are the full-build snapshots, also for consumers with test-build links.
    table = pq.read_table(
        root / "packages.parquet",
        columns=["cpv", "dependencies"],
        filters=[("cpv", "in", consumers)],
    )
    expected = {k: flags[k] for k in ("SLOT", "USE", "BUILD_TIME", "BINPKGMD5")}
    observed = unique((r["cpv"], unique(parse(r["dependencies"]))[CPV]) for r in table.to_pylist())
    require(observed == dict.fromkeys(consumers, expected), "release consumer dependency mismatch")
    return expected


def shipped(root, pins):
    [runtime] = rows(
        root, "runtime", ["base_sha256", "target_binpkgs", "outputs", "unpublished_outputs"]
    )
    require(
        runtime["base_sha256"] == pins["base_tar_sha256"]
        and runtime["outputs"] == [{"path": REAL, "case_id": CASE}]
        and not runtime["unpublished_outputs"],
        "installed output mapping",
    )
    [target] = runtime["target_binpkgs"]
    commands = rows(
        root,
        "invocations",
        [
            *COLUMNS,
            "inputs",
            "args",
            "output_sha256",
            "output_size",
            "machine",
        ],
    )
    [link] = [c for c in commands if c["role"] != "configure-probe"]
    args = link.pop("args")
    items = unique((i["path"], i) for i in link.pop("inputs") if not i["path"].startswith("/"))
    direct = [f".libs/{u}.o" for u in UNITS]
    require(
        len(commands) == 9
        and link["case_id"] == CASE
        and link["role"] == "shipped"
        and link["exit"] == 0
        and link["output_kind"] == "dyn"
        and link["machine"] == "x86-64"
        and link["flavor"] == "lld"
        and link["origin"] == "full-build"
        and link["cwd"] == f"/var/tmp/portage/{CPV}/work/{PF}/src"
        and link["output"] == ".libs/" + Path(REAL).name
        and "-shared" in args
        and args[args.index("-soname") + 1] == SONAME
        and "--version-script=./libmnl.map" in args
        and items.keys() == {*direct, "libmnl.map"}
        and [a for a in args if a in direct] == direct
        and all(not i["response_file"] and not i["owner"] for i in items.values()),
        "release libmnl link",
    )
    return {
        "link": link,
        "runtime": runtime,
        "inputs": items,
        "configure_probes": len(commands) - 1,
    }, target


def indexed_objects(root, digests):
    table = pq.read_table(root / "objects.parquet", filters=[("sha256", "in", list(digests))])
    objects = validate.index(table.to_pylist(), "sha256")
    require(len(objects) == len(digests), "object coverage")
    return objects


def installed_outputs(root, shared, base, exports):
    table = pq.read_table(
        root / "runtime.parquet",
        columns=[
            "cpv",
            "base_sha256",
            "dependencies",
            "equal_use_substitutions",
            "target_binpkgs",
            "outputs",
        ],
        filters=[("cpv", "in", shared["consumers"])],
    )
    runtime = validate.index(table.to_pylist())
    missing = sorted(set(shared["consumers"]) - runtime.keys())
    cases = {r["case_id"]: r for r in shared["cases"]}
    groups, found = {}, set()
    for cpv, entry in runtime.items():
        require(
            entry["base_sha256"] == base
            and not entry["equal_use_substitutions"]
            and not any(d["cpv"].startswith("net-libs/libmnl-") for d in entry["dependencies"]),
            f"unexpected runtime dependency: {cpv}",
        )
        for output in entry["outputs"]:
            cid = output["case_id"]
            if cid in cases:
                case = cases[cid]
                require(cid not in found and case["cpv"] == cpv, "ambiguous shipped output")
                [digest] = entry["target_binpkgs"]
                groups.setdefault(digest, []).append((case, output["path"]))
                found.add(cid)
    require(
        len(groups) == 20
        and len(found) == 40
        and found == {cid for cid, case in cases.items() if case["role"] == "shipped"},
        "incomplete shipped outputs",
    )
    objects = indexed_objects(root, groups)
    binaries = consumer_packages(root, groups, objects, exports)
    return {"binaries": binaries, "packages": objects, "without_runtime_row": missing}


def debug_context(root, shared, blob, installed):
    pilot = root / "pilot"
    require(
        not list(occurrences(pilot / "invocations.parquet"))
        and all(
            CPV not in o["owners"] and o["sha256"] != SHARED
            for o in validate.table(pilot, "objects")
        )
        and CPV not in validate.index(parse((pilot / "base-recipes.json").read_bytes())),
        "unexpected pilot coverage",
    )
    g20 = root / "g20"
    [case] = list(occurrences(g20 / "invocations.parquet"))
    [obj] = [row for row in validate.table(g20, "objects") if row["sha256"] == SHARED]
    require(
        case["cpv"] == CONSUMER
        and case["case_id"] == "f2ce8fe8936151e7d9c7a525"
        and case["flavor"] == "bfd"
        and case["exit"] == 0
        and case["alias"] in shared["aliases"]
        and case["size"] == obj["size"] == len(blob)
        and obj["owners"] == [CPV]
        and obj["release_match"]
        and not obj["direct_object"]
        and obj["pack"] == "data/pack-00000.tar"
        and obj["member"] == SHARED + ".zst",
        "debug object or alias mismatch",
    )
    with tarfile.open(g20 / obj["pack"], "r:") as pack:
        require(member(pack, pack.getmember(obj["member"]), obj) == blob, "debug library differs")
    [rec] = [c for c in rows(g20, "invocations", cpv=CONSUMER) if c["case_id"] == case["case_id"]]
    require(case_duplicates.evidence(rec, True)["canonical"] == case["case_id"], "debug case ID")
    [release] = [
        c
        for c in shared["cases"]
        if c["cpv"] == CONSUMER
        and role_evidence.target(c) == role_evidence.target(case)
        and c["exit"] == 0
    ]
    [match] = [
        rec
        for rec in rows(root, "invocations", COLUMNS, CONSUMER)
        if rec["exit"] == 0
        and rec["output"]
        and role_evidence.target(rec) == role_evidence.target(case)
    ]
    require(match["case_id"] == release["case_id"], "ambiguous release role")
    output = installed["binaries"][release["case_id"]]
    require(output["direct"], "ethtool release dependency")
    return {
        "pilot_inputs": [],
        "case": case,
        "object": obj,
        "same_output_release": release,
        "release_installed": {"case_id": release["case_id"], "path": output["path"]},
        "decision": None,
    }


def recover(root):
    pins = check_cache(root)
    source, files, data = sources(root, pins)
    owner, selection, texts = notices(root, data, files["README"])
    release, target = shipped(root, pins)
    digests = [SHARED, target, *(i["sha256"] for i in release["inputs"].values())]
    objects = indexed_objects(root, digests)
    blobs = ranges(root, objects)
    shared = references(root, objects[SHARED])
    installed, recipe = installations(root, source, files, blobs, target, shared["aliases"])
    flags = installed["base"]["flags"]
    shared["dependency"] = check_dependencies(root, shared["consumers"], flags)
    require(
        installed["target"]["library"]["build_ids"] == [release["link"]["output_build_id"]],
        "target build ID mismatch",
    )
    for item in release["inputs"].values():
        require(item["size"] == len(blobs[item["sha256"]]), "direct input size")
    release["functions"] = direct_objects(
        release["inputs"], blobs, files, version_map(files[SCRIPT])
    )
    outputs = installed_outputs(root, shared, pins["base_tar_sha256"], release["functions"])
    debug = debug_context(root, shared, blobs[SHARED], outputs)
    mapping = {
        "pins": pins,
        "sources": source,
        "notices": selection,
        "installed": installed,
        "shared": shared,
        "objects": objects,
        "ranges": RANGES,
        "release": release,
        "debug": debug,
        "consumer_outputs": outputs,
        "limitations": [
            "No libmnl input in the pilot. The g20 debug link and installed release executable are distinct.",
            "ELF dependencies cover shipped release outputs only. No runtime loader or test-build state verified.",
            "No private captures, role decisions, rebuild, replay, source completeness or redistribution review.",
        ],
        "review_required": True,
    }
    return owner, recipe, mapping, texts


def extract(root, out):
    require(not out.exists(), "use a fresh output directory")
    owner, recipe, mapping, texts = recover(root)
    out.mkdir(mode=0o700)
    for name, data in texts.items():
        path = out / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)

    def save(name, obj):
        raw = (json.dumps(obj, indent=2, sort_keys=True) + "\n").encode()
        (out / name).write_bytes(raw)
        return sha(raw)

    hashes = {
        "base-recipes.json": save("base-recipes.json", [recipe]),
        "mapping.json": save("mapping.json", mapping),
    }
    evidence = {
        "owners": {CPV: owner},
        "packages": {},
        "review_required": True,
        "files": hashes.copy(),
    }
    hashes["evidence.json"] = save("evidence.json", evidence)
    return hashes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    try:
        for name, digest in extract(args.cache, args.out).items():
            print(digest, name)
    except (OSError, ValueError, TypeError, KeyError, tarfile.TarError, zstandard.ZstdError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
