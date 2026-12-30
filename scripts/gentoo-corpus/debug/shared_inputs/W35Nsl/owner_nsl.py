#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow>=17", "pyelftools>=0.32", "zstandard>=0.22"]
# ///
"""Recover private libnsl owner evidence offline from the fetch.sh cache."""

import argparse
from collections import Counter
import io
import json
from pathlib import Path
import sys
import tarfile

import pyarrow as pa
import pyarrow.compute as pc
import pyarrow.parquet as pq
import zstandard
from elftools.elf.elffile import ELFFile

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from base_evidence import URL, require, sha, verify
from effective_restrictions import MANIFEST
from retry_plan import PILOT, REVISION, SOURCES, TREE
from review_notices import decode, unique

import nsl_installed as installed
from nsl_installed import REAL, VDB
from nsl_sources import CPV, DIST, DIST_PATH, EBUILD, LICENSE, PF, TEXTS, notices, one, sources

SHARED = "01a9e64f2b24779125cc00c4c023ab370996625cd6afe05e5025891fe99473ab"
SLICES = {
    "00000": (5074432, "7cdb60168f0070f15b0f4c92561de39fdf99708e117a69f2bb9f2e871ed23760"),
    "00147": (345044480, "46baf37d853d144cdccd692a9cc9ddd6be9983a61c87627814cefd8d88a8b202"),
}


def sums(folder, digest):
    path = folder / "SHA256SUMS"
    verify(path, digest)
    return unique(line.split("  ", 1)[::-1] for line in path.read_text().splitlines())


def provenance(cache):
    pilot = cache / "pilot"
    hashes = sums(pilot, MANIFEST)
    for name in (
        "provenance.json",
        "base-recipes.json",
        "recipes.json",
        "root-symlinks.json",
        "packages.parquet",
        "objects.parquet",
        "invocations.parquet",
        "licenses.parquet",
        "sources.parquet",
    ):
        verify(pilot / name, hashes[name])
    pins = decode((pilot / "provenance.json").read_bytes())
    require(pins["sources"] == SOURCES and pins["tree"] == TREE, "pilot provenance")
    release = pins["release_files"]
    root = sums(cache / "root", release["SHA256SUMS"])
    src = sums(cache / "src", release["src/SHA256SUMS"])
    # runtime and variants are pinned transitively by the two root manifests.
    release = release | {
        "runtime.parquet": root["runtime.parquet"],
        "src/variants.parquet": src["variants.parquet"],
    }
    for folder, index, names in (
        ("root", root, ["packages", "licenses", "objects", "invocations", "runtime"]),
        ("src", src, ["configurations", "sources", "variants"]),
    ):
        for name in names:
            path = name + ".parquet"
            key = ("src/" if folder == "src" else "") + path
            require(index[path] == release[key], f"inconsistent {key}")
            verify(cache / folder / path, index[path])
    for term in TEXTS:
        require(hashes[f"notices/{term}.txt"] == src["gentoo/licenses/" + term], term)

    # This pilot pins the runtime. Neither debug case is a libnsl consumer.
    for name in ("base-recipes", "recipes"):
        require(
            all(row["cpv"] != CPV for row in decode((pilot / (name + ".json")).read_bytes())),
            "unexpected pilot recipe",
        )
    for name in ("sources", "packages", "licenses", "objects"):
        rows = pq.read_table(pilot / (name + ".parquet")).to_pylist()
        require(
            all(
                r.get("cpv") != CPV and CPV not in r.get("owners", []) and r.get("sha256") != SHARED
                for r in rows
            ),
            f"pilot {name} overlap",
        )
    cases = pq.read_table(pilot / "invocations.parquet").to_pylist()
    require(
        cases
        and all(
            c["cpv"] != CPV
            and all(i["owner"] != CPV and i["sha256"] != SHARED for i in c["inputs"])
            for c in cases
        ),
        "pilot invocation overlap",
    )
    info = dict(
        revision=REVISION,
        pilot=PILOT,
        pilot_manifest_sha256=MANIFEST,
        pilot_cases=[c["case_id"] for c in cases],
        pilot_matches=0,
        provenance_sha256=hashes["provenance.json"],
        release=pins["release"],
        tree=TREE,
        sources=SOURCES,
        base_tar_sha256=pins["base_tar_sha256"],
        release_files=release,
    )
    return info, src


def observations(index):
    """Keep raw spellings, all release roles and failures, separately from target links."""
    cases, paths, targets = {}, {}, []
    columns = [
        "cpv",
        "case_id",
        "role",
        "origin",
        "exit",
        "inputs",
        "cwd",
        "output",
        "output_kind",
        "output_sha256",
        "output_size",
        "output_build_id",
        "machine",
        "flavor",
        "replay_status",
    ]
    for batch in pq.ParquetFile(index).iter_batches(4096, columns=columns):
        targets.extend(batch.filter(pc.equal(batch.column("cpv"), CPV)).to_pylist())
        groups = batch.column("inputs")
        flat = groups.flatten()
        selected = pc.or_kleene(
            pc.equal(flat.field("owner"), CPV), pc.equal(flat.field("sha256"), SHARED)
        )
        if not pc.any(selected).as_py():
            continue
        parents = groups.value_parent_indices().filter(selected).to_pylist()
        for idx, item in zip(parents, flat.filter(selected).to_pylist(), strict=True):
            path = item["path"]
            item["symlinks"] = decode(item["symlinks"])
            require(
                item["owner"] == CPV
                and item["sha256"] == SHARED
                and item["real_path"] == REAL
                and item["response_file"] is False
                and paths.setdefault(path, item) == item,
                f"conflicting input {path}",
            )
            case = batch.column("case_id")[idx].as_py()
            require(case not in cases, f"ambiguous libnsl use {case}")
            cases[case] = {
                k: batch.column(k)[idx].as_py() for k in ("cpv", "role", "origin", "exit")
            }
            cases[case]["path"] = path
    require(cases, "no release references")
    return cases, paths, targets


def packages(index, consumers):
    """Join the full-build installed snapshots without materializing every dependency."""
    wanted = pa.array(sorted(consumers | {CPV}))
    fields = [
        "cpv",
        "cp",
        "dependencies",
        "tree_commit",
        "build_ok",
        "license",
        "restrict",
        "slot",
        "use",
        "iuse",
        "cflags",
        "cxxflags",
        "ldflags",
        "keyword",
        "lld_exit",
    ]
    snapshots = {}
    for batch in pq.ParquetFile(index).iter_batches(128, columns=fields):
        for row in batch.filter(pc.is_in(batch.column("cpv"), value_set=wanted)).to_pylist():
            key = row["cpv"]
            require(key not in snapshots and row["tree_commit"] == TREE, key)
            snapshots[key] = unique(decode(row.pop("dependencies")))[CPV]
            if key == CPV:
                package = row
    require(snapshots.keys() == consumers | {CPV}, "incomplete package snapshot")
    require(
        package["cp"] == "net-libs/libnsl"
        and package["build_ok"]
        and package["lld_exit"] == 0
        and package["license"] == LICENSE
        and package["slot"] == "0/3",
        "release package",
    )
    return package, snapshots


def objects(cache, info, target, gpkg_sha, consumer_count):
    local = {i["sha256"] for i in target["inputs"] if not i["owner"]}
    base = info["base_tar_sha256"]
    wanted = local | {SHARED, base, gpkg_sha}
    rows = pq.read_table(
        cache / "root/objects.parquet", filters=[("sha256", "in", sorted(wanted))]
    ).to_pylist()
    index = unique((r["sha256"], r) for r in rows)
    require(
        index.keys() == wanted
        and index[SHARED]["shared"]
        and index[SHARED]["packages"] == consumer_count
        and not index[gpkg_sha]["shared"],
        "release object index",
    )
    verify(cache / "base.tar", base)
    require((cache / "base.tar").stat().st_size == index[base]["size"], "base size")
    pack = "data/pack-00004.tar"
    verify(cache / "root" / pack, info["release_files"][pack])

    with tarfile.open(cache / "root" / pack, "r:") as tar:
        (entry,) = tar.getmembers()
        require(
            entry.isfile()
            and entry.name == base + ".zst"
            and index[base]["pack"] == pack
            and entry.offset_data == index[base]["offset"]
            and entry.size == index[base]["stored_size"],
            "base pack member",
        )

    blobs = {}
    info["slices"] = {}
    for number, (start, digest) in SLICES.items():
        path = cache / (number + ".slice")
        verify(path, digest)
        info["slices"][f"data/pack-{number}.tar"] = dict(
            offset=start, size=path.stat().st_size, sha256=digest
        )
        with tarfile.open(path, "r:") as tar:
            for entry in tar:
                key = entry.name.removesuffix(".zst")
                row = index[key]
                require(
                    entry.isfile()
                    and entry.name == key + ".zst"
                    and key not in blobs
                    and row["pack"] == f"data/pack-{number}.tar"
                    and start + entry.offset_data == row["offset"]
                    and entry.size == row["stored_size"],
                    f"wrong pack member {key}",
                )
                blob = zstandard.ZstdDecompressor().decompress(
                    tar.extractfile(entry).read(),
                    max_output_size=row["size"],
                    allow_extra_data=False,
                )
                require(len(blob) == row["size"] and sha(blob) == key, f"wrong object {key}")
                blobs[key] = blob
    require(blobs.keys() == wanted - {base}, "missing pack objects")
    return index, blobs


def release_link(targets, runtime, base):
    (link,) = [r for r in targets if r["role"] == "shipped"]
    require(all(r is link or r["role"] == "configure-probe" for r in targets), "target roles")
    require(
        link["origin"] == "full-build"
        and link["flavor"] == "lld"
        and link["machine"] == "x86-64"
        and link["exit"] == 0
        and link["output_kind"] == "dyn"
        and link["output"] == ".libs/" + Path(REAL).name
        and runtime["base_sha256"] == base
        and runtime["outputs"] == [{"path": REAL, "case_id": link["case_id"]}],
        "runtime or shipped link mismatch",
    )
    return link


def units(link, blobs, upstream, library_sources):
    """Compare the distribution lists, release link, ELF file symbols and version script."""
    local = unique((i["path"], i) for i in link["inputs"] if not i["owner"])
    script = f"/var/tmp/portage/{CPV}/work/{PF}/src/libnsl.map"
    require(link["cwd"] == f"/var/tmp/portage/{CPV}/work/{PF}-abi_x86_64.amd64/src", "cwd")
    expected = {".libs/" + Path(name).stem + ".o": name for name in library_sources}
    require(local.keys() == expected.keys() | {script}, "link and Makefile sources differ")
    result = {}
    for path, row in local.items():
        data = blobs[row["sha256"]]
        require(row["size"] == len(data) and not row["response_file"], path)
        if path == script:
            member = "src/libnsl.map"
            require(data == upstream[member], "linker map differs from source")
        else:
            member = expected[path]
            obj = ELFFile(io.BytesIO(data))
            names = [
                s.name
                for s in obj.get_section_by_name(".symtab").iter_symbols()
                if s["st_info"]["type"] == "STT_FILE"
            ]
            require(
                obj["e_type"] == "ET_REL"
                and obj["e_machine"] == "EM_X86_64"
                and names == [Path(member).name],
                f"STT_FILE mismatch {path}",
            )
        result[path] = dict(
            object_sha256=row["sha256"],
            member=PF + "/" + member,
            basis="identical" if path == script else "Makefile.am and STT_FILE",
        )
    return result


def check_snapshots(snapshots, base, target):
    # All consumers carry the same installed identity in the full-build index.
    def identity(record):
        return {k: record["fields"].get(k) for k in ("USE", "SLOT", "BUILD_TIME", "BINPKGMD5")}

    expected = identity(base)
    for key, snapshot in snapshots.items():
        require(
            snapshot == (identity(target) if key == CPV else expected),
            f"package snapshot mismatch {key}",
        )
    return expected


def stage(cache, out):
    if out.exists() or out.is_symlink():
        raise ValueError("supply a new private output directory")
    info, hashes = provenance(cache)
    root = cache / "root"
    cases, paths, targets = observations(root / "invocations.parquet")
    consumers = {c["cpv"] for c in cases.values()}
    package, snapshots = packages(root / "packages.parquet", consumers)
    terms = one(root / "licenses.parquet")
    require(
        terms["license"] == LICENSE
        and terms["license_variants"] == [LICENSE]
        and terms["uses"] == ["input", "runtime", "target"],
        "release licenses",
    )
    runtime = one(root / "runtime.parquet", ["base_sha256", "target_binpkgs", "outputs"])
    link = release_link(targets, runtime, info["base_tar_sha256"])
    (gpkg_sha,) = runtime["target_binpkgs"]
    index, blobs = objects(cache, info, link, gpkg_sha, len(consumers))

    target_raw, target_image = installed.gpkg(blobs[gpkg_sha])
    root_links = decode((cache / "pilot/root-symlinks.json").read_bytes())
    base_raw, base_image, other = installed.base_files(
        cache / "base.tar", blobs[SHARED], paths, root_links
    )
    target = installed.metadata(target_raw, package)
    base = installed.metadata(base_raw, package)
    require(decode(target["fields"]["REPO_REVISIONS"]) == {"gentoo": TREE}, "target tree")
    inherited = target["fields"]["INHERITED"]
    require(set(inherited.split()) == set(base["fields"]["INHERITED"].split()), "eclasses")
    source, upstream, texts, ebuild = sources(cache / "src", hashes, package, inherited)
    delta = installed.compare_ebuilds(base_raw[EBUILD], target_raw[EBUILD], ebuild)
    for record, raw, image in [(base, base_raw, base_image), (target, target_raw, target_image)]:
        record["contents_lines"] = installed.image_files(
            raw, image, source["installed_interfaces"], upstream
        )
        record["library"] = installed.library(
            image[REAL], record["fields"], upstream["src/libnsl.map"]
        )
    require(target["library"]["build_ids"] == [link["output_build_id"]], "target build ID")
    require(
        target_image[REAL] != base_image[REAL]
        and {p: d for p, d in target_image.items() if p != REAL}
        == {p: d for p, d in base_image.items() if p != REAL},
        "unexpected image differences",
    )
    snapshot = check_snapshots(snapshots, base, target)

    target["package_inputs"] = units(link, blobs, upstream, source["library_sources"])
    target["other_input_count"] = len(link["inputs"]) - len(target["package_inputs"])
    target["link"] = {k: v for k, v in link.items() if k != "inputs"}
    target["runtime"] = runtime
    target["configure_probes"] = len(targets) - 1
    base["location"] = VDB
    base["aliases"] = {p: base_image[p] for p in installed.ALIASES}
    recipe = dict(
        cpv=CPV,
        location=VDB,
        flags={k: base["fields"][k] for k in (*installed.FLAGS, "BINPKGMD5")},
        build_environment_sha256=base["build_environment_sha256"],
        ebuild_sha256=base["ebuild_sha256"],
        archives=[
            dict(
                file=DIST,
                size=source["archive"]["size"],
                sha256=hashes[DIST_PATH],
                url=URL + DIST_PATH,
            )
        ],
    )
    out.mkdir(mode=0o700)

    def write(name, value):
        data = (json.dumps(value, sort_keys=True, indent=2) + "\n").encode()
        (out / name).write_bytes(data)
        return sha(data)

    digest = write("base-recipes.json", [recipe])
    owner = notices(upstream, texts, out)
    references = write("references.json", cases)
    write(
        "evidence.json",
        dict(
            owners={CPV: owner},
            packages={},
            review_required=True,
            provenance=info,
            base_recipes_sha256=digest,
            references_sha256=references,
            objects=index,
            source=source,
            release_package=package,
            release_license=terms,
            release_target=target,
            installed=base,
            ebuild_changes=delta,
            excluded_so_1=other,
            inputs=dict(
                paths=paths,
                consumers=len(consumers),
                cases=len(cases),
                full_build_snapshot=snapshot,
                origins=Counter(c["origin"] for c in cases.values()),
                counts=Counter(c["path"] for c in cases.values()),
                roles=Counter(c["role"] for c in cases.values()),
                failed_links=sum(c["exit"] != 0 for c in cases.values()),
            ),
            limitations=[
                "No pilot libnsl input. Match each private capture independently before assigning any role.",
                "Full-build dependency snapshots cannot identify the installation of a test build.",
                "The release build ID connects the shipped link and the GPKG. The base ELF differs.",
                "Filenames and ELF symbols do not prove which source bytes were compiled.",
                "Historical base tree and eclasses unknown. No rebuild, patch replay or signature check.",
                "Review notice coverage, generated files, external dependencies and source obligations.",
            ],
        ),
    )
    return digest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    try:
        print(stage(args.cache, args.out))
    except (ValueError, KeyError, OSError, EOFError, tarfile.TarError, zstandard.ZstdError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
