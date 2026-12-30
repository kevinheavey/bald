"""Join the pinned release indexes, pack ranges and consumer installations."""

from collections import defaultdict
from pathlib import Path

import pyarrow.parquet as pq

import role_evidence
from pilot.part2.extract import index
from review_owners import parse, require, sha, unique
from shared_inputs.Flex.recover_flex import MANIFESTS, PILOT, ROOT, SOURCE, TREE, fetch
from shared_inputs.W36Bg.bg_installed import (
    CLI, DEP, LIB, REAL, STATIC, SYMLINKS, gpkg, installed_elf, pack_object,
)
from shared_inputs.W36Bg.bg_sources import CPV, LICENSE, USE, rows
from validate import PINS

TARGET = ROOT + "gentoo-debug/wave-20261228-c/g09/"
BCRON = ROOT + "gentoo-debug/recovery-20261229/w016/part-04/"
PARTS = {
    TARGET: "fbcd49602f0cc3bf6b135cbe058fbd348c0956795ea14b16e34e25b3db94e0a7",
    BCRON: "b5deaa69742f9c8d0cc3be846e870169c1d9014023334cb5cc694059b69b4aef",
}
# One bounded span per pack. Includes each selected member's tar header.
RANGES = {
    "data/pack-00066.tar": "ebb116c523386cc8b632549d35437adf36572438d9a8c9e33077daf9bc3626e4",
    "data/pack-00149.tar": "5410b1caccf23de90001567c6034bc22ed1a2a0db9f62914228688169af9d105",
    "data/pack-00185.tar": "fe25acd89a5cb0958df843179aee74d4cbff8f1c790de4b2dc3e28d860c73d57",
    "data/pack-00194.tar": "4d8308bc1ee6f81acf256384ab369872387c6d79d94849dd9ebd8a3ddc0b5102",
}
KEYS = ("cpv", "origin", "case_id", "cwd", "output", "role", "exit", "flavor",
        "ebuild_phase", "output_kind", "output_sha256", "output_size", "output_build_id",
        "replay_status")


def provenance(release):
    for base, digest in PARTS.items():
        sums = release.file(base, "SHA256SUMS", digest)
        release.hashes[base] = index(sums.read_bytes())
    pins = {}
    for base in (PILOT, TARGET, BCRON):
        meta = parse(release.file(base, "provenance.json").read_bytes())
        require(all(meta[k] == PINS[k] for k in (
            "tree", "tree_archive_sha256", "base_tar_sha256", "profile", "bald",
            "capture", "linker_sha256", "configuration")),
                "inconsistent pilot or debug part")
        files = meta["release_files"]
        require(files["SHA256SUMS"] == MANIFESTS[ROOT]
                and all(files[k] == release.hashes[ROOT][k] for k in (
                    "packages.parquet", "licenses.parquet", "objects.parquet", "invocations.parquet"
                )), "wrong release pins")
        sources = files if base == PILOT else meta["source_indexes"]
        prefix = "src/" if base == PILOT else ""
        require(meta.get("source_release", meta.get("sources")) == SOURCE.rstrip("/").split("/")[-1]
                and sources[prefix + "SHA256SUMS"] == MANIFESTS[SOURCE]
                and all(sources[prefix + k] == release.hashes[SOURCE][k]
                        for k in ("configurations.parquet", "sources.parquet")), "source pins")
        if base != PILOT:
            require(files["runtime.parquet"] == release.hashes[ROOT]["runtime.parquet"],
                    "wrong runtime index")
        if base == PILOT:
            require(meta["release"] == PINS["release"], "wrong pilot release")
        pins[base] = meta
    pilot = pq.read_table(release.file(PILOT, "invocations.parquet")).to_pylist()
    require(len(pilot) == 2 and all(r["cpv"] != CPV and all(
        i["owner"] != CPV and i["sha256"] not in (LIB, STATIC) for i in r["inputs"]
    ) for r in pilot), "unexpected pilot input")
    return pins


def references(release):
    """Find all occurrences, including the unshared archive used by one consumer."""
    query = """
        SELECT DISTINCT cpv FROM (
            SELECT cpv, unnest(inputs) AS i FROM read_parquet(?)
        ) WHERE i.owner = ? OR i.sha256 IN (?, ?) OR i.real_path = ?
          OR i.path IN (?, ?, ?)
        ORDER BY cpv
    """
    consumers = [c for c, in release.rows(ROOT, "invocations", query, (
        CPV, LIB, STATIC, REAL, CLI, "/usr/lib64/libbg.so", "/usr/lib64/bglibs/libbg.so"
    ))]
    require(len(consumers) == 3 and CPV not in consumers, "unexpected release consumers")
    targets = [CPV, *consumers]

    def read(name, columns):
        return pq.read_table(release.file(ROOT, name + ".parquet"), columns=columns,
                             filters=[("cpv", "in", targets)]).to_pylist()

    links = read("invocations", [*KEYS, "inputs"])
    products = [r for r in links if r["cpv"] == CPV and r["origin"] == "full-build"
                and (r["role"] == "shipped" or r["output"].startswith(".libs/"))]
    paths = {CLI, "/usr/lib64/libbg.so", "/usr/lib64/bglibs/libbg.so"}
    uses = [r for r in links if r["cpv"] != CPV and any(
        i["owner"] == CPV or i["sha256"] in (LIB, STATIC)
        or i["path"] in paths or i["real_path"] == REAL for i in r["inputs"])]
    other = [r for r in links if r["cpv"] == CPV and r not in products]
    probes = [r for r in other if r["origin"] == "full-build"]
    require(len(other) == 199 and len(probes) == 22 and all(
        r["output"].startswith("sys/try") and r["role"] == "build-internal" for r in probes
    ) and all(r["origin"] == "test-build" and r["role"] != "shipped"
              for r in other if r not in probes), "unexpected other bglibs links")
    require(len(products) == 8 and len(uses) == 18 and all(
        r["exit"] == 0 and r["origin"] == "full-build" and r["flavor"] == "lld"
        and r["replay_status"] == "identical"
        for r in products + uses), "release link set changed")
    runtime = unique((r["cpv"], r) for r in read(
        "runtime", ["cpv", "base_sha256", "target_binpkgs", "dependencies", "outputs",
                    "unpublished_outputs", "equal_use_substitutions"]
    ))
    deps = release.rows(ROOT, "runtime", """
        SELECT cpv, d FROM (SELECT cpv, unnest(dependencies) d FROM read_parquet(?))
        WHERE d.cpv = ? ORDER BY cpv
    """, (CPV,))
    require(deps == [(cpv, {"cpv": CPV, "use": USE, "sha256": DEP}) for cpv in consumers]
            and runtime.keys() == set(targets)
            and all(r["base_sha256"] == PINS["base_tar_sha256"]
                    and len(r["target_binpkgs"]) == 1 and not r["unpublished_outputs"]
                    and not r["equal_use_substitutions"] for r in runtime.values()),
            "inconsistent installed dependencies")
    # Include the test builds for the ordinary role helper. In particular,
    # their bg-installer labels disagree with the full-build evidence.
    require(release.hashes[ROOT]["invocations.parquet"] == role_evidence.RELEASE_SHA256
            and ROOT.endswith("/" + role_evidence.REVISION + "/"), "role release pin")
    wanted = defaultdict(set)
    for row in products + uses:
        wanted[row["cpv"]].add(Path(row["output"]).name)
    return products, uses, runtime, role_evidence.release_index(links, wanted)


def objects(release, products, runtime):
    needed = {LIB, STATIC, DEP, *(r["target_binpkgs"][0] for r in runtime.values())}
    needed.update(i["sha256"] for link in products for i in link["inputs"] if not i["owner"])
    table = pq.read_table(release.file(ROOT, "objects.parquet"),
                          filters=[("sha256", "in", sorted(needed))])
    entries = unique((r["sha256"], r) for r in table.to_pylist())
    require(entries.keys() == needed, "missing release objects")
    groups = defaultdict(list)
    for row in entries.values():
        groups[row["pack"]].append(row)
    require(groups.keys() == RANGES.keys(), "unexpected release packs")
    blobs, ranges = {}, {}
    for pack, group in groups.items():
        start = min(o["offset"] for o in group) - 512
        end = max(o["offset"] + o["stored_size"] for o in group)
        require(0 <= start < end <= start + (4 << 20), "invalid release span")
        path = release.cache / f"{Path(pack).stem}-{start}-{end}"
        download = not path.exists() and not release.offline
        data = fetch(ROOT + pack, f"{start}-{end-1}") if download else path.read_bytes()
        require(len(data) == end - start and sha(data) == RANGES[pack], f"bad pack range {pack}")
        for row in group:
            blobs[row["sha256"]] = pack_object(data, row, start)
        if download:
            path.write_bytes(data)
        ranges[pack] = dict(offset=start, size=len(data), sha256=sha(data), members=len(group))
    return blobs, entries, ranges


def packages(release, target, dependency, runtime):
    (package,) = rows(release, ROOT, "packages")
    (license_row,) = rows(release, ROOT, "licenses")
    require(package["tree_commit"] == TREE and package["build_ok"] and package["lld_exit"] == 0
            and package["restrict"] == "" and license_row["license"] == LICENSE
            and license_row["license_variants"] == [LICENSE]
            and set(license_row["uses"]) == {"input", "runtime", "target"}, "wrong release metadata")
    for build in (target, dependency):
        require(all(package[k.lower()] == build["flags"][k] for k in (
            "SLOT", "USE", "IUSE", "LICENSE", "CFLAGS", "CXXFLAGS", "LDFLAGS"
        )), "package flags differ")
    snapshots = {}
    for cpv, text in release.rows(ROOT, "packages", """
        SELECT cpv, dependencies FROM read_parquet(?) WHERE contains(dependencies, ?)
    """, (CPV,)):
        record = unique(parse(text))[CPV]
        ref = target if cpv == CPV else dependency
        require(record == {k: ref["flags"].get(k) for k in ("SLOT", "USE", "BUILD_TIME", "BINPKGMD5")},
                f"wrong installed dependency for {cpv}")
        snapshots[cpv] = record
    require(snapshots.keys() == runtime.keys() | {"sys-apps/ucspi-unix-1.0-r1"},
            "unexpected bglibs snapshot")
    del package["dependencies"]
    return dict(package=package, license=license_row, snapshots=snapshots)


def aliases(image, data):
    # Literal paths and ordered links, including the relative second hop in bcron.
    paths = {}
    for path in ("/usr/lib64/libbg.so", "/usr/lib64/bglibs/libbg.so", CLI):
        real, links = path, []
        if path != CLI:
            real = REAL
            links.append({"link": path, "target": SYMLINKS[path]})
            if path.endswith("/bglibs/libbg.so"):
                next_path = "/usr/lib64/bglibs/libbg.so.2.0.0"
                links.append({"link": next_path, "target": SYMLINKS[next_path]})
        digest = STATIC if path == CLI else LIB
        require(data[digest] == image[real], f"dependency input mismatch {path}")
        paths[path] = dict(owner=CPV, path=path, real_path=real if links else "",
                           symlinks=links, sha256=digest, size=len(image[real]), response_file=False)
    return paths


def uses(row, paths):
    matched = []
    for j, item in enumerate(row["inputs"]):
        if (item["owner"] == CPV or item["sha256"] in (LIB, STATIC)
                or item["path"] in paths or item["real_path"] == REAL):
            public = {k: item[k] for k in ("owner", "path", "real_path", "size", "sha256",
                                           "response_file", "symlinks")}
            public["symlinks"] = parse(public["symlinks"])
            require(paths.get(item["path"]) == public, f"unverified alias: {item['path']}")
            matched.append({"index": j, "path": item["path"]})
    require(matched, f"missing input {row['case_id']}")
    return matched


def consumer_roles(links, runtime, data, paths):
    results = {}
    for cpv, rt in runtime.items():
        if cpv == CPV:
            continue
        (digest,) = rt["target_binpkgs"]
        meta, image, _ = gpkg(data[digest], cpv)
        installed = unique((x["case_id"], x["path"]) for x in rt["outputs"])
        require(installed.keys() == {r["case_id"] for r in links
                                     if r["cpv"] == cpv and r["role"] == "shipped"},
                f"wrong runtime cases for {cpv}")
        for row in links:
            if row["cpv"] != cpv:
                continue
            case = row["case_id"]
            record = {k: row[k] for k in KEYS}
            record["uses"] = uses(row, paths)
            if case in installed:
                path = installed[case]
                info = installed_elf(meta, path, image[path])
                require(row["output_build_id"] == info["build_id"] and "libbg.so.2" in info["needed"],
                        f"missing bglibs dependency for {path}")
                record.update(installed_path=path, elf=info, gpkg_sha256=digest)
            else:
                require(row["role"] == "test" and row["output"] == "test-sched", "unknown link")
            record["decision"] = None
            results[case] = record
    require(len(results) == 18 and sum(len(r["uses"]) for r in results.values()) == 20,
            "incomplete release consumer evidence")
    return results
