"""Recover private notice evidence for two pinned shared library inputs."""

import argparse
import bz2
import hashlib
import io
import json
import re
import tarfile
from collections import Counter
from pathlib import Path

import pyarrow.compute as pc
import pyarrow.parquet as pq

RELEASE = "74401795299e7be1654b8dd0f72a8b41ab0f639e"
SOURCES = "d816a027f196fc4fa25e17e3fa50815deac0e394"
PILOT = "gentoo-debug/recovery-20261230/w001/part-01"
MANIFEST = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"
URL = f"https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/resolve/{SOURCES}/"
LZ4 = "app-arch/lz4-1.11.1"
ZSTD = "app-arch/zstd-1.6.0"
GPKG = "a0b86d555d8c8229ec1824315f70f917572a92a4d4627db74ba5c65e08d557dd"
PATCH = "gentoo/app-arch/zstd/files/zstd-1.5.4-no-find-valgrind.patch"
NOTES = {
    LZ4: [
        (
            "Check lib/ BSD-2 separately from GPL-2.0-or-later outside lib/ "
            "unless otherwise specified. Verify bundled xxHash attribution."
        )
    ],
    ZSTD: [
        (
            "Keep both alternatives. Check Meta's non-endorsement clause, "
            "Tino Reichardt, xxHash, legacy BSD notices and Yuta Mori's "
            "divsufsort permission notice separately."
        )
    ],
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def verify(path, expected):
    with path.open("rb") as stream:
        require(
            hashlib.file_digest(stream, "sha256").hexdigest() == expected,
            f"SHA-256 mismatch: {path}",
        )


def manifest(path, expected):
    verify(path, expected)
    return {
        name: digest
        for digest, name in (
            line.split("  ", 1) for line in path.read_text().splitlines()
        )
    }


def release_inputs(root, records):
    for record in records.values():
        record["path_counts"] = Counter()
    for batch in pq.ParquetFile(root / "invocations.parquet").iter_batches(
        columns=["inputs"], batch_size=2048
    ):
        inputs = pc.list_flatten(batch.column(0))
        owners = pc.struct_field(inputs, "owner")
        selected = inputs.filter(pc.or_(pc.equal(owners, LZ4), pc.equal(owners, ZSTD)))
        for item in selected.to_pylist():
            record = records[item["owner"]]
            if item["sha256"] == record["sha256"]:
                require(
                    item["real_path"] == record["real_path"]
                    and item["size"] == record["size"],
                    "unexpected installed path",
                )
                record["path_counts"][item["path"]] += 1
    for cpv, record in records.items():
        require(record["path_counts"], f"no release inputs for {cpv}")


def read(tar, name):
    member = tar.getmember(name)
    require(member.isfile() and member.size <= 16 << 20, f"invalid member {name}")
    return tar.extractfile(member).read()


def installed(image, prefix, real, library):
    links = {}
    path = real.split(".so.")[0] + ".so"
    for target in (path + ".1", real):
        entry = image.getmember(prefix + path)
        require(entry.issym() and entry.linkname == Path(target).name, path)
        links[path] = entry.linkname
        path = target
    require(read(image, prefix + real) == library, f"wrong library: {real}")
    return links


def metadata(tar, location, pf):
    fields = ["USE", "CFLAGS", "CXXFLAGS", "LICENSE", "RESTRICT", "INHERITED"]
    flags = {f: read(tar, location + "/" + f).decode().strip() for f in fields}
    env = read(tar, location + "/environment.bz2")
    saved = bz2.decompress(env)
    for key, value in [("RESTRICT", flags["RESTRICT"]), ("-x A", pf + ".tar.gz")]:
        matches = re.findall(
            rb"^declare " + key.encode() + rb'="([^"]*)"$', saved, re.MULTILINE
        )
        require(matches == [value.encode()], f"conflicting {pf} {key}")
    return {
        "flags": flags,
        "build_environment_sha256": sha(env),
        "ebuild_sha256": sha(read(tar, location + "/" + pf + ".ebuild")),
    }


def recover(root, cpv, base):
    pf = cpv.split("/")[1]
    name, version = pf.split("-")
    real = f"/usr/lib64/lib{name}.so.{version}"
    library = (root / (name + ".so")).read_bytes()
    digest = sha(library)
    if cpv == LZ4:
        verify(root / "lz4.gpkg", GPKG)
        with tarfile.open(root / "lz4.gpkg") as package:

            def inner(kind):
                data = read(package, f"{pf}-2/{kind}.tar.xz")
                return tarfile.open(fileobj=io.BytesIO(data), mode="r:xz")

            with inner("image") as image, inner("metadata") as meta:
                links = installed(image, "image", real, library)
                row = metadata(meta, "metadata", pf)
                require(
                    read(meta, "metadata/PF").decode().strip() == pf
                    and read(meta, "metadata/CATEGORY").strip() == b"app-arch",
                    cpv,
                )
        origin = GPKG
        location = f"{pf}-2/metadata.tar.xz!metadata"
    else:
        verify(root / "base.tar", base)
        location = "var/db/pkg/" + cpv
        with tarfile.open(root / "base.tar") as image:
            links = installed(image, ".", real, library)
            row = metadata(image, "./" + location, pf)
            contents = read(image, "./" + location + "/CONTENTS").decode().splitlines()
            md5 = hashlib.md5(library, usedforsecurity=False).hexdigest()
            entries = [
                f"obj {real} {md5}",
                *(f"sym {p} -> {t}" for p, t in links.items()),
            ]
            require(
                all(
                    any(line.startswith(e + " ") for line in contents) for e in entries
                ),
                "VDB CONTENTS mismatch",
            )
        origin = base

    objects = pq.read_table(
        root / "objects.parquet",
        filters=[("sha256", "in", [digest, origin]), ("shared", "=", True)],
    ).to_pylist()
    require(len(objects) == 2, "missing shared object or container")
    row.update(cpv=cpv, location=location)
    return row, {
        "real_path": real,
        "symlinks": links,
        "sha256": digest,
        "size": len(library),
        "container_sha256": origin,
        "objects": objects,
    }


def notices(archive, pf, names, output):
    def emit(path, data):
        dest = output / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
        return {"path": path, "sha256": sha(data)}

    # Include embedded notices in amalgamated legacy sources as well as headers.
    blocks = {}
    with tarfile.open(archive) as tar:
        upstream = [emit(f"{pf}/{n}", read(tar, f"{pf}/{n}")) for n in names]
        for member in tar:
            path = member.name
            if path.startswith(pf + "/lib/") and path.endswith((".h", ".c", ".S")):
                for block in re.findall(rb"/\*.*?\*/", read(tar, path), re.DOTALL):
                    if b"copyright" in block.lower():
                        blocks.setdefault(block, []).append(path)
    data = b"\n\n".join(
        "\n".join(paths).encode() + b"\n" + block for block, paths in blocks.items()
    )
    require(data, "no library notices")
    upstream.append(emit(f"{pf}/library-notices.txt", data))
    return upstream


def stage(root, output):
    pilot = manifest(root / "SHA256SUMS", MANIFEST)
    verify(root / "provenance.json", pilot["provenance.json"])
    provenance = json.loads((root / "provenance.json").read_bytes())
    require(provenance["sources"] == SOURCES, "wrong sources revision")
    hashes = provenance["release_files"]
    for name in ("objects.parquet", "invocations.parquet", "licenses.parquet"):
        verify(root / name, hashes[name])
    release = manifest(root / "release-SHA256SUMS", hashes["SHA256SUMS"])
    verify(root / "runtime.parquet", release["runtime.parquet"])
    deps = pc.list_flatten(
        pq.read_table(root / "runtime.parquet", columns=["dependencies"])[
            "dependencies"
        ]
    )
    lz4 = deps.filter(pc.equal(pc.struct_field(deps, "cpv"), LZ4)).to_pylist()
    require({dep["sha256"] for dep in lz4} == {GPKG}, "unexpected LZ4 dependency")
    sources = manifest(root / "src-SHA256SUMS", hashes["src/SHA256SUMS"])
    verify(root / "sources.parquet", hashes["src/sources.parquet"])
    output.mkdir(parents=True)
    recipes, owners, inputs = [], {}, {}
    for cpv in (LZ4, ZSTD):
        row, inputs[cpv] = recover(root, cpv, provenance["base_tar_sha256"])
        pf = cpv.split("/")[1]
        flags = row["flags"]
        if cpv == LZ4:
            require({dep["use"] for dep in lz4} == {flags["USE"]}, "LZ4 USE mismatch")
        filters = [("cpv", "=", cpv)]
        (license_row,) = pq.read_table(
            root / "licenses.parquet", filters=filters
        ).to_pylist()
        (src,) = pq.read_table(root / "sources.parquet", filters=filters).to_pylist()
        require(
            "input" in license_row["uses"]
            and flags["LICENSE"] == src["license"] == license_row["license"],
            cpv,
        )
        archive = root / (pf + ".tar.gz")
        require(
            archive.name == Path(src["file"]).name
            and archive.stat().st_size == src["size"]
            and src["sha256"] == sources[src["file"]],
            "source mismatch",
        )
        verify(archive, src["sha256"])
        ebuild = f"gentoo/app-arch/{pf.split('-')[0]}/{pf}.ebuild"
        require(row["ebuild_sha256"] == sources[ebuild], "installed ebuild mismatch")
        inputs[cpv]["tree_files"] = {ebuild: sources[ebuild]}
        if cpv == ZSTD:
            verify(root / Path(PATCH).name, sources[PATCH])
            inputs[cpv]["tree_files"][PATCH] = sources[PATCH]
        row["archives"] = [
            {
                "file": archive.name,
                "sha256": src["sha256"],
                "size": src["size"],
                "url": URL + src["file"],
            }
        ]
        recipes.append(row)
        names = (
            ["LICENSE", "lib/LICENSE", "programs/COPYING"]
            if cpv == LZ4
            else ["LICENSE", "COPYING"]
        )
        upstream = notices(archive, pf, names, output)
        texts = {}
        for token in ("BSD-2" if cpv == LZ4 else "BSD", "GPL-2"):
            path = "gentoo/licenses/" + token
            source = root / ("src-" + token)
            verify(source, sources[path])
            dest = output / path
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(source.read_bytes())
            texts[token] = {"path": path, "sha256": sources[path]}
        owners[cpv] = {
            "license": flags["LICENSE"],
            "restrict": flags["RESTRICT"],
            "exceptions": NOTES[cpv],
            "upstream": upstream,
            "texts": texts,
        }

    release_inputs(root, inputs)
    evidence = {
        "owners": owners,
        "packages": {},
        "inputs": inputs,
        "review_required": True,
        "release": RELEASE,
        "sources": SOURCES,
        "pilot": PILOT,
        "tree": provenance["tree"],
    }
    for filename, value in [
        ("evidence.json", evidence),
        ("base-recipes.json", recipes),
    ]:
        (output / filename).write_text(
            json.dumps(value, indent=2, sort_keys=True) + "\n"
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    stage(args.cache, args.out)
