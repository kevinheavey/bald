#!/usr/bin/env python3
# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow==27.0.0", "pyelftools==0.32", "zstandard==0.26.0"]
# ///
"""Build a private, offline evidence pool for the installed binutils libraries."""

import argparse
import bz2
import hashlib
import io
import json
import re
import subprocess
import sys
import tarfile
import tempfile
from collections import Counter
from pathlib import Path

import pyarrow as pa
import pyarrow.compute as pc
import pyarrow.parquet as pq
import zstandard
from elftools.elf.elffile import ELFFile

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from base_evidence import SOURCES, require, sha, verify
from owner_paths import Base, contents

sys.path.insert(0, str(Path(__file__).resolve().parent))
from binutils_sources import (
    CPV,
    PF,
    check_tree,
    notices,
    object_filename,
    package_sources,
    verify_manifest_entry,
)

REVISION = "74401795299e7be1654b8dd0f72a8b41ab0f639e"
PILOT = "gentoo-debug/recovery-20261230/w001/part-01"
PILOT_SHA = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"
VDB = "var/db/pkg/" + CPV
LIB = "/usr/lib64/"
STATIC = LIB + "libiberty.a"


def checksums(folder, expected):
    path = folder / "SHA256SUMS"
    verify(path, expected)
    return {
        name: digest
        for digest, name in (
            line.split("  ", 1) for line in path.read_text().splitlines()
        )
    }


def verify_indexes(cache):
    """Anchor both root manifests in the specified pilot before reading Parquet."""
    pilot = cache / "pilot"
    sums = checksums(pilot, PILOT_SHA)
    for name in (
        "provenance.json",
        "base-recipes.json",
        "invocations.parquet",
        "objects.parquet",
        "packages.parquet",
        "licenses.parquet",
    ):
        verify(pilot / name, sums[name])
    pins = json.loads((pilot / "provenance.json").read_bytes())
    require(pins["sources"] == SOURCES, "wrong sources revision")
    release = pins["release_files"]
    root = checksums(cache / "root", release["SHA256SUMS"])
    src = checksums(cache / "src", release["src/SHA256SUMS"])
    for directory, table, names in (
        ("root", root, ["packages", "licenses", "objects", "invocations", "runtime"]),
        ("src", src, ["sources", "configurations"]),
    ):
        for stem in names:
            name = stem + ".parquet"
            key = name if directory == "root" else "src/" + name
            # runtime.parquet is covered by the authenticated root manifest.
            if key in release:
                require(table[name] == release[key], f"conflicting pins for {key}")
            verify(cache / directory / name, table[name])
    verify(cache / "base.tar", pins["base_tar_sha256"])
    return pins, root, src


def rows(path, columns=None):
    return pq.read_table(path, columns=columns, filters=[("cpv", "=", CPV)]).to_pylist()


def object_bytes(cache, row):
    digest = row["sha256"]
    path = cache / "ranges" / (digest + ".zst")
    require(path.stat().st_size == row["stored_size"], f"wrong range size for {digest}")
    return decode_object(row, path.read_bytes())


def decode_object(row, data):
    digest = row["sha256"]
    require(zstandard.frame_content_size(data) in (-1, row["size"]), "wrong frame size")
    raw = zstandard.ZstdDecompressor(max_window_size=2 << 20).decompress(
        data, max_output_size=row["size"], allow_extra_data=False
    )
    require(
        len(raw) == row["size"] and sha(raw) == digest, f"wrong object for {digest}"
    )
    return raw


def metadata(files, recipe, package, installed):
    """Read declarations as data. Never evaluate ebuilds or the saved environment."""
    env = bz2.decompress(files["environment.bz2"])

    def saved(key):
        values = re.findall(
            rb"^declare (?:-x |-- )?" + key.encode() + rb'="([^"\n]*)"$',
            env,
            re.MULTILINE,
        )
        require(len(values) == 1, f"missing or ambiguous saved {key}")
        return values[0].decode().strip()

    fields = (
        "CATEGORY PF CHOST SLOT USE LICENSE RESTRICT INHERITED CFLAGS CXXFLAGS LDFLAGS"
    )
    flags = {k: files[k].decode().strip() for k in fields.split()}
    for k, value in flags.items():
        require(value and saved(k) == value, f"saved {k} mismatch")
    require(
        flags.pop("CATEGORY") + "/" + flags.pop("PF") == CPV, "wrong installed package"
    )
    for k in ("USE", "LICENSE", "RESTRICT", "SLOT"):
        require(flags[k] == package[k.lower()], f"inconsistent {k}")
    for k in ("IUSE", "BUILD_TIME", "EAPI", "repository"):
        flags[k] = files[k].decode().strip()
    require(
        flags["IUSE"] == package["iuse"] and flags["repository"] == "gentoo",
        "wrong recipe",
    )
    require(sha(files[PF + ".ebuild"]) == recipe["ebuild_sha256"], "ebuild mismatch")
    require(
        saved("A").split() == [a["file"] for a in recipe["archives"]],
        "saved A mismatch",
    )
    require(
        saved("MY_P") == "binutils-2.47"
        and saved("PATCH_BINUTILS_VER") == "2.47"
        and saved("PATCH_VER") == "1"
        and saved("EAPI") == flags["EAPI"] == "8",
        "unexpected source version or EAPI",
    )
    revisions = json.loads(files["REPO_REVISIONS"])
    if installed:
        for k in ("BUILD_ID", "BINPKGMD5"):
            flags[k] = files[k].decode().strip()
        require(revisions == {}, "unexpected base tree record")
    else:
        require(revisions == {"gentoo": package["tree_commit"]}, "wrong target tree")
        for k in ("CFLAGS", "CXXFLAGS", "LDFLAGS"):
            require(flags[k] == package[k.lower()], f"wrong target {k}")
    return {
        "flags": flags,
        "ebuild_sha256": recipe["ebuild_sha256"],
        "build_environment_sha256": sha(files["environment.bz2"]),
        "contents_sha256": sha(files["CONTENTS"]),
        "repo_revisions": revisions,
    }


def target_package(raw):
    """Verify the independent, single-package runtime build, including its GPKG manifest."""
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:") as pkg:
        prefix = PF + "/"
        manifest = pkg.extractfile(prefix + "Manifest").read().decode().splitlines()
        parts = {}
        for name in ("gpkg-1", "metadata.tar.zst", "image.tar.zst"):
            data = pkg.extractfile(prefix + name).read()
            verify_manifest_entry(manifest, "DATA", name, data)
            if name.endswith(".zst"):
                parts[name] = zstandard.ZstdDecompressor().decompress(
                    data, max_output_size=16 << 20
                )
    with tarfile.open(fileobj=io.BytesIO(parts["metadata.tar.zst"]), mode="r:") as meta:
        files = {
            m.name.removeprefix("metadata/"): meta.extractfile(m).read()
            for m in meta
            if m.isfile()
        }
    return files, tarfile.open(fileobj=io.BytesIO(parts["image.tar.zst"]), mode="r:")


def library_inventory(files, archive, prefix):
    """Require the image, CONTENTS and ELF dependency records to agree."""
    records = {}
    for claim in contents(CPV, files["CONTENTS"]):
        path = claim["path"]
        if not path.startswith(LIB):
            continue
        require(path not in records, f"duplicate claim for {path}")
        records[path] = claim
    dynamic = {}
    for line in files["NEEDED.ELF.2"].decode().splitlines():
        arch, path, soname, _, needed, abi = line.split(";")
        require((arch, abi) == ("X86_64", "x86_64") and path not in dynamic, path)
        dynamic[path] = (soname, needed.split(","))
    result, payloads = {}, {}
    for path, claim in sorted(records.items()):
        entry = archive.getmember(prefix + path)
        if claim["kind"] == "sym":
            target = claim["target"]
            require(
                entry.issym()
                and entry.linkname == target
                and "/" not in target
                and records[LIB + target]["kind"] == "obj",
                f"bad library link {path}",
            )
            result[path] = {"target": target, "line": claim["line"]}
            continue
        require(entry.isfile() and entry.size <= 16 << 20, path)
        data = archive.extractfile(entry).read()
        require(
            hashlib.md5(data, usedforsecurity=False).hexdigest() == claim["md5"],
            f"bad CONTENTS digest for {path}",
        )
        row = {
            "sha256": sha(data),
            "size": len(data),
            "md5": claim["md5"],
            "line": claim["line"],
        }
        result[path] = row
        payloads[path] = data
        if path == STATIC:
            require(data.startswith(b"!<arch>\n"), "expected libiberty.a")
            continue
        elf = ELFFile(io.BytesIO(data))
        require(elf["e_type"] == "ET_DYN" and elf["e_machine"] == "EM_X86_64", path)
        tags = elf.get_section_by_name(".dynamic")
        (soname,) = [t.soname for t in tags.iter_tags("DT_SONAME")]
        needed = [t.needed for t in tags.iter_tags("DT_NEEDED")]
        require(dynamic.pop(path) == (soname, needed), f"NEEDED mismatch for {path}")
        (note,) = elf.get_section_by_name(".note.gnu.build-id").iter_notes()
        row.update(soname=soname, needed=needed, build_id=note["n_desc"])
    require(not dynamic and STATIC in payloads, "incomplete library inventory")
    return result, payloads


def check_input(base, item):
    """An empty real_path means the literal path already named the regular file."""
    probe = base.inspect(item["path"])
    require(
        item["owner"] == probe.get("base_owner") == CPV
        and not item["response_file"]
        and (item["real_path"] or item["path"]) == probe["real"]
        and json.loads(item["symlinks"]) == probe["symlinks"]
        and item["sha256"] == probe["base"]["sha256"]
        and item["size"] == probe["base"]["size"],
        f"installed ownership mismatch for {item['path']}",
    )
    return probe["real"]


def argument_matches(args, item, libraries):
    """Return only literal library requests, keeping the rest of argv private."""
    real = item["resolved"]
    aliases = {p for p, row in libraries.items() if LIB + row.get("target", "") == real}
    names = {item["path"], real, *aliases}
    requests = {"-l:" + Path(name).name for name in names}
    for name in names:
        match = re.fullmatch(r"lib(\w+)\.(?:so|a)", Path(name).name)
        if match:
            requests.add("-l" + match[1])
    return [arg for arg in args if arg in names or arg in requests]


def release_links(path, base, outputs, target, digests, libraries):
    """Cross-check every exact owner observation and the target's own shipped links."""
    columns = [
        "cpv",
        "case_id",
        "inputs",
        "args",
        "role",
        "exit",
        "origin",
        "flavor",
        "output",
        "output_kind",
        "output_sha256",
        "output_size",
        "output_build_id",
        "cwd",
    ]
    shipped = {r["case_id"]: r["path"] for r in outputs}
    require(len(shipped) == len(outputs), "duplicate shipped output")
    links, inputs = [], []
    expected = pa.array(list(digests))
    for batch in pq.ParquetFile(path).iter_batches(batch_size=2048, columns=columns):
        groups = batch.column("inputs")
        flat = groups.flatten()
        owned = pc.equal(flat.field("owner"), CPV)
        matches = pc.is_in(flat.field("sha256"), value_set=expected)
        require(owned.equals(matches), "release owner and installed hashes disagree")
        selected = pc.indices_nonzero(owned)
        if len(selected):
            parents = groups.value_parent_indices()
            for index in selected.to_pylist():
                item = flat[index].as_py()
                real = check_input(base, item)
                i = parents[index].as_py()
                record = {
                    "consumer": batch.column("cpv")[i].as_py(),
                    "case_id": batch.column("case_id")[i].as_py(),
                    "input_index": index - groups.offsets[i].as_py(),
                    "origin": batch.column("origin")[i].as_py(),
                    "flavor": batch.column("flavor")[i].as_py(),
                    "link_role": batch.column("role")[i].as_py(),
                    "exit": batch.column("exit")[i].as_py(),
                    "resolved": real,
                    **item,
                    "symlinks": json.loads(item["symlinks"]),
                }
                record["argument_matches"] = argument_matches(
                    batch.column("args")[i].as_py(), record, libraries
                )
                inputs.append(record)

        for row in batch.filter(pc.equal(batch.column("cpv"), CPV)).to_pylist():
            if row["role"] != "shipped":
                continue
            installed = shipped.pop(row["case_id"])
            require(
                row["exit"] == 0
                and row["output_kind"] == "dyn"
                and row["origin"] == "full-build"
                and row["flavor"] == "lld"
                and row["output"] == ".libs/" + Path(installed).name
                and row["output_build_id"] == target[installed]["build_id"],
                f"wrong runtime placement for {installed}",
            )
            row["local_inputs"] = [
                {k: x[k] for k in ("path", "sha256", "size")}
                for x in row.pop("inputs")
                if not x["owner"]
            ]
            del row["args"]
            row["component"] = Path(row.pop("cwd")).name
            links.append(dict(row, installed=installed))
    require(not shipped and inputs, "missing release links")
    by_case = {}
    for item in inputs:
        by_case.setdefault(item["case_id"], set()).add(item["resolved"])
    for item in inputs:
        soname = libraries[item["resolved"]].get("soname")
        item["same_case_needed_by"] = sorted(
            p
            for p in by_case[item["case_id"]]
            if soname in libraries[p].get("needed", [])
        )
    return inputs, links


def target_inputs(cache, links):
    """Read only the indexed frames within each target span. Ignore padding and unrelated frames."""
    spans = {}
    for path in (cache / "target").iterdir():
        pack, start = path.name.split("-")
        spans.setdefault(f"data/pack-{pack}.tar", []).append((int(start), path))

    inputs = [x for link in links for x in link["local_inputs"]]
    wanted = {x["sha256"] for x in inputs}
    rows = pq.read_table(
        cache / "root/objects.parquet", filters=[("sha256", "in", sorted(wanted))]
    ).to_pylist()
    index = {r["sha256"]: r for r in rows}
    require(
        index.keys() == wanted and len(rows) == len(index), "incomplete target index"
    )
    outputs = {link["output_sha256"] for link in links}
    for item in inputs:
        digest = item["sha256"]
        row = index[digest]
        require(row["size"] == item["size"], "wrong local input size")
        if "kind" in row:
            continue
        offset, size = row["offset"], row["stored_size"]
        covering = [
            (path, offset - start)
            for start, path in spans.get(row["pack"], [])
            if start <= offset and offset + size <= start + path.stat().st_size
        ]
        require(len(covering) == 1, f"missing or overlapping target span for {digest}")
        path, pos = covering[0]
        with path.open("rb") as f:
            f.seek(pos)
            raw = decode_object(row, f.read(size))
        name = item["path"]
        if name.endswith(".o"):
            row.update(
                kind="object", stt_file=object_filename(ELFFile(io.BytesIO(raw)))
            )
        elif name.endswith(".ver"):
            row["kind"] = "version script"
        elif name.endswith("/pic/libiberty.a") and raw.startswith(b"!<arch>\n"):
            row["kind"] = "local PIC archive"
        else:
            require(name.endswith(".so") and digest in outputs, "unmatched local DSO")
            row["kind"] = "shipped link output"
    return index


def check_consumers(packages, inputs, flags):
    consumers = {item["consumer"] for item in inputs}
    expected = {k: flags[k] for k in ("BUILD_TIME", "BINPKGMD5", "SLOT", "USE")}
    wanted = pa.array(sorted(consumers))
    batches = pq.ParquetFile(packages).iter_batches(
        batch_size=256, columns=["cpv", "dependencies"]
    )
    for batch in batches:
        for row in batch.filter(
            pc.is_in(batch.column("cpv"), value_set=wanted)
        ).to_pylist():
            matches = [d for key, d in json.loads(row["dependencies"]) if key == CPV]
            require(matches == [expected], f"conflicting installation for {row['cpv']}")
            consumers.remove(row["cpv"])
    require(not consumers, "missing consumer package metadata")


def check_pilot(folder, digests):
    cases = pq.read_table(
        folder / "invocations.parquet", columns=["case_id", "inputs"]
    ).to_pylist()
    objects = pq.read_table(folder / "objects.parquet").to_pylist()
    packages = pq.read_table(
        folder / "packages.parquet", columns=["cpv", "owners"]
    ).to_pylist()
    require(
        not rows(folder / "licenses.parquet")
        and all(CPV != r["cpv"] and CPV not in r["owners"] for r in packages)
        and all(
            CPV != r["cpv"]
            for r in json.loads((folder / "base-recipes.json").read_bytes())
        )
        and all(
            CPV not in row["owners"] and row["sha256"] not in digests for row in objects
        )
        and all(
            item["owner"] != CPV and item["sha256"] not in digests
            for row in cases
            for item in row["inputs"]
        ),
        "unexpected pilot overlap",
    )
    return {r["case_id"]: len(r["inputs"]) for r in cases}


def release_metadata(root, pins):
    (package,) = rows(
        root / "packages.parquet",
        [
            "cpv",
            "cp",
            "keyword",
            "tree_commit",
            "build_ok",
            "license",
            "use",
            "iuse",
            "slot",
            "restrict",
            "cflags",
            "cxxflags",
            "ldflags",
        ],
    )
    (licenses,) = rows(root / "licenses.parquet")
    (runtime,) = rows(
        root / "runtime.parquet",
        ["cpv", "base_sha256", "target_binpkgs", "outputs", "unpublished_outputs"],
    )
    require(
        package["build_ok"]
        and package["tree_commit"] == pins["tree"]
        and package["license"] == licenses["license"] == "|| ( GPL-3 LGPL-3 )"
        and licenses["license_variants"] == [package["license"]]
        and set(licenses["uses"]) == {"input", "runtime", "target"}
        and package["restrict"] == "test"
        and "test" not in package["use"].split()
        and runtime["base_sha256"] == pins["base_tar_sha256"]
        and not runtime["unpublished_outputs"],
        "inconsistent release metadata",
    )
    return package, licenses, runtime


def installed_headers(base, files):
    """Hash the installed headers, preserving the generated BFD variants separately."""
    result = {}
    for claim in contents(CPV, files["CONTENTS"]):
        path = claim["path"]
        if not path.startswith("/usr/include/"):
            continue
        proof = base.inspect(path)
        require(proof.get("base_owner") == CPV, f"bad installed header {path}")
        row = dict(proof["base"], line=claim["line"], real=proof["real"])
        if claim["kind"] == "sym":
            row["target"] = claim["target"]
        if path.endswith("/bfd.h"):
            data = base.archive.extractfile(base.members[path]).read()
            require(b"generated" in data[:200], path)
            row["generated"] = data.splitlines()[0].decode()
        else:
            row["source"] = "include/" + Path(path).name
        result[path] = row
    return result


def installed_build(cache, base, source, src_sums, package, out):
    archive = base.archive
    prefix = "/" + VDB + "/"
    files = {
        k.removeprefix(prefix): archive.extractfile(m).read()
        for k, m in base.members.items()
        if k.startswith(prefix) and m.isfile()
    }
    installed = metadata(files, source, package, installed=True)
    source["tree"] = check_tree(
        cache, base, source, src_sums, installed["flags"], package["tree_commit"], out
    )
    installed["libraries"], bodies = library_inventory(files, archive, ".")
    installed["headers"] = installed_headers(base, files)
    for path in installed["libraries"]:
        require(
            base.inspect(path).get("base_owner") == CPV,
            f"ambiguous installed owner {path}",
        )
    return installed, bodies


def release_objects(cache, digests, gpkg, pins, root_sums):
    """Verify the full base pack and find the separate object ranges."""
    root = cache / "root"
    wanted = [*digests, gpkg, pins["base_tar_sha256"]]
    records = pq.read_table(
        root / "objects.parquet", filters=[("sha256", "in", wanted)]
    ).to_pylist()
    objects = {r["sha256"]: r for r in records}
    require(len(records) == len(objects), "duplicate release digest")
    container = objects.pop(pins["base_tar_sha256"])
    require(
        container["size"] == (cache / "base.tar").stat().st_size
        and root_sums[container["pack"]] == pins["release_files"][container["pack"]],
        "wrong base object",
    )
    verify(root / container["pack"], root_sums[container["pack"]])
    with tarfile.open(root / container["pack"], mode="r:") as pack:
        (member,) = pack.getmembers()
        require(
            member.isfile()
            and member.name == pins["base_tar_sha256"] + ".zst"
            and member.offset_data == container["offset"]
            and member.size == container["stored_size"],
            "inconsistent base range",
        )
    return objects, container


def target_build(raw, source, package, runtime):
    meta, image = target_package(raw)
    with image:
        target = metadata(meta, source, package, installed=False)
        target["libraries"], bodies = library_inventory(meta, image, "image")
    require(
        {r["path"] for r in runtime["outputs"]} == bodies.keys() - {STATIC},
        "inconsistent shipped output paths",
    )
    return target


def verify_inputs(cache, objects, inputs, digests, bodies):
    require(objects.keys() == {x["sha256"] for x in inputs}, "incomplete input index")
    for item in inputs:
        item["shared"] = objects[item["sha256"]]["shared"]
    for digest, row in objects.items():
        refs = [i for i in inputs if i["sha256"] == digest]
        require(
            object_bytes(cache, row) == bodies[digests[digest]],
            "pack differs from installed file",
        )
        require(
            len({i["consumer"] for i in refs}) == row["packages"],
            "consumer count mismatch",
        )
        row.update(
            real_path=digests[digest],
            path_counts=Counter(i["path"] for i in refs),
            successful_by_role=Counter(i["link_role"] for i in refs if i["exit"] == 0),
            failed_by_role=Counter(i["link_role"] for i in refs if i["exit"] != 0),
            with_literal_argument=sum(bool(i["argument_matches"]) for i in refs),
            occurrences=len(refs),
            cases=len({i["case_id"] for i in refs}),
        )


def recover(cache, out):
    pins, root_sums, src_sums = verify_indexes(cache)
    root = cache / "root"
    package, licenses, runtime = release_metadata(root, pins)
    (gpkg,) = runtime["target_binpkgs"]
    source = package_sources(cache / "src", src_sums, package)
    with tarfile.open(cache / "base.tar", mode="r:") as archive:
        base = Base(archive)
        installed, bodies = installed_build(cache, base, source, src_sums, package, out)
        digests = {sha(data): path for path, data in bodies.items()}
        pilot_cases = check_pilot(cache / "pilot", digests)
        objects, container = release_objects(cache, digests, gpkg, pins, root_sums)
        target_object = objects.pop(gpkg)
        target = target_build(
            object_bytes(cache, target_object), source, package, runtime
        )
        require(
            installed["libraries"].keys() == target["libraries"].keys()
            and all(
                target["libraries"][p]["sha256"] != digest
                for digest, p in digests.items()
            ),
            "unexpected target/base overlap",
        )
        inputs, links = release_links(
            root / "invocations.parquet",
            base,
            runtime["outputs"],
            target["libraries"],
            digests,
            installed["libraries"],
        )
    del base, archive
    check_consumers(root / "packages.parquet", inputs, installed["flags"])
    verify_inputs(cache, objects, inputs, digests, bodies)
    local = target_inputs(cache, links)
    owner, attribution = notices(
        cache / "src", src_sums, installed, bodies[STATIC], links, local, out
    )
    shared = {r["real_path"] for r in objects.values() if r["shared"]}
    shared_paths = {
        path: CPV
        for path, entry in installed["libraries"].items()
        if path in shared or LIB + entry.get("target", "") in shared
    }
    recipe = {
        "cpv": CPV,
        "location": VDB,
        "archives": source["archives"],
        "flags": installed["flags"],
        "ebuild_sha256": installed["ebuild_sha256"],
        "build_environment_sha256": installed["build_environment_sha256"],
    }

    def write(name, data):
        encoded = (json.dumps(data, indent=2, sort_keys=True) + "\n").encode()
        (out / name).write_bytes(encoded)
        return sha(encoded)

    recipe_sha = write("base-recipes.json", [recipe])
    attribution_sha = write("attribution.json", attribution)
    input_sha = write("inputs.json", inputs)
    write(
        "base-evidence.json",
        {
            "owners": {CPV: owner},
            "packages": {},
            "redistributable": False,
            "review_required": True,
            "revision": REVISION,
            "pilot": PILOT,
            "manifest_sha256": PILOT_SHA,
            "base_tar_sha256": pins["base_tar_sha256"],
            "pilot_cases_checked": pilot_cases,
            "pilot_cases": [],
            "shared_paths": shared_paths,
            "release": pins["release"],
            "release_files": {
                **pins["release_files"],
                "runtime.parquet": root_sums["runtime.parquet"],
            },
            "tree": pins["tree"],
            "sources": SOURCES,
            "package": package,
            "licenses": licenses,
            "source": source,
            "base": {**installed, "object": container},
            "target": {
                **target,
                "object": target_object,
                "shipped_links": links,
                "local_inputs": local,
            },
            "release_inputs": objects,
            "installed_without_release_object": sorted(
                digests[d] for d in digests.keys() - objects.keys()
            ),
            "occurrences": len(inputs),
            "cases": len({i["case_id"] for i in inputs}),
            "consumer_packages": len({i["consumer"] for i in inputs}),
            "inputs_sha256": input_sha,
            "base_recipes_sha256": recipe_sha,
            "attribution_sha256": attribution_sha,
            "limitations": [
                "Range checks cover the indexed objects. Only the base pack was fetched and hashed in full.",
                "No claim that every observed link succeeded, shipped, retained a DSO or used any particular archive member.",
                "No pilot use or private capture assignment. Check every new raw path, link chain, digest and owner.",
                "Base REPO_REVISIONS is empty. The separate target's links and USE do not prove the installed build history.",
                "Any supplemental signature covers only the GNU archive. No independent key trust or build-time signature claim.",
                "No reproduction of the installed build, determination of complete sources or legal clearance.",
                "Source names, selected comments and file-specific permissions require independent review.",
            ],
        },
    )
    return recipe_sha


def extract(cache, out):
    require(not out.exists() and not out.is_symlink(), f"output already exists: {out}")
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        stage = Path(tmp) / "pool"
        stage.mkdir(mode=0o700)
        digest = recover(cache, stage)
        stage.rename(out)
    return digest


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    try:
        print(extract(args.cache, args.out))
    except (
        OSError,
        ValueError,
        KeyError,
        EOFError,
        subprocess.CalledProcessError,
        tarfile.TarError,
        zstandard.ZstdError,
    ) as exc:
        sys.exit(f"binutils-libs evidence: {exc}")
