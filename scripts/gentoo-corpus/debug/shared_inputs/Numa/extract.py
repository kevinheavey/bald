"""Recover the numactl dependency from pinned release files, offline."""

import argparse
import bz2
import io
import json
import re
import sys
import tarfile
from pathlib import Path

import pyarrow.compute as pc
import pyarrow.parquet as pq
import zstandard

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from base_evidence import SOURCES, URL, members, require, sha, verify

PF = "numactl-2.0.19"
CPV = "sys-process/" + PF
LIB = "4435b6d72f1632d3acb219b6cbf5d2a9b31b8ac4fe9504882b1a15c6de0bcdd7"
DEP = "59dc2e637e240842265306b53a813bb224511e44303483edc50b0b4722e584a1"
REAL = "/usr/lib64/libnuma.so.1.0.0"
LINKS = ["/usr/lib64/libnuma.so", "/usr/lib64/libnuma.so.1"]
PATCH = "numactl-2.0.18-numademo-cflags.patch"
PINS = {
    "dep.zst": "73360dcf162e1b34b9daf153d49c3966b9f61a6baad88015fdaf4fcd038b0f5d",
    "lib.zst": "93354487f9344a786f6dfa2d10283532c66c9a2ef3f718364e87145040f7ae1f",
    "provenance.json": "767ef2d00371c7032a7426f91fdcb400752428d550babb7413a4eeca64f29a44",
    "objects.parquet": "1d95ccc6557ea1e287c0fa865437660649dc522b9dad0e4547efee5fbbe133bf",
    "root-runtime.parquet": "96809a1c395dac2c02c58aac39bca353dc8ef572342279cde1a078d97454d2ff",
    "Manifest": "c8ff177ccf7996732362c2b8e70deaf0f705045ba0144f0594aef9d938a54266",
    PATCH: "4d948be2ecacc562fa3878fd42e81f7a30767b97fcc4a1b6d1267d4e9fad40e5",
    "GPL-2": "59e059925b76ca8d2052ce840c56b19e1f574bf871af4c6a9a4999a743c0615b",
    "LGPL-2.1": "52d024c4c5f16771c9edee3fecd906d397b4ab3a90ba90bca15858a54dd4dc5c",
}


def unpack(blob, prefix, names):
    with tarfile.open(fileobj=io.BytesIO(blob)) as archive:
        return {n: archive.extractfile(prefix + n).read() for n in names}


def installed(root):
    rows = pq.read_table(
        root / "root-objects.parquet", filters=[("sha256", "in", [LIB, DEP])]
    ).to_pylist()
    blobs = {}
    for row in rows:
        digest = row["sha256"]
        data = (root / ("lib.zst" if digest == LIB else "dep.zst")).read_bytes()
        require(row["shared"] and len(data) == row["stored_size"], "wrong shared range")
        blob = zstandard.ZstdDecompressor().decompress(
            data, max_output_size=row["size"]
        )
        require(len(blob) == row["size"] and sha(blob) == digest, "wrong pack bytes")
        blobs[digest] = blob

    inner = unpack(blobs[DEP], PF + "-7/", ["metadata.tar.xz", "image.tar.xz"])
    with tarfile.open(fileobj=io.BytesIO(inner["image.tar.xz"])) as image:
        for path in LINKS:
            entry = image.getmember("image" + path)
            require(entry.issym() and entry.linkname == Path(REAL).name, path)
        require(image.extractfile("image" + REAL).read() == blobs[LIB], REAL)

    meta = unpack(
        inner["metadata.tar.xz"],
        "metadata/",
        [
            "CATEGORY",
            "PF",
            "environment.bz2",
            PF + ".ebuild",
            "LICENSE",
            "USE",
            "CFLAGS",
            "CXXFLAGS",
            "INHERITED",
            "BUILD_ID",
        ],
    )
    env = meta.pop("environment.bz2")
    saved = bz2.decompress(env)
    for name, value in [("RESTRICT", b""), ("-x A", b"numactl-2.0.19.tar.gz")]:
        matches = re.findall(
            rb"^declare " + name.encode() + rb'="([^"]*)"$', saved, re.M
        )
        require(matches == [value], name)
    require(
        meta.pop(PF + ".ebuild") == (root / (PF + ".ebuild")).read_bytes(), "ebuild"
    )
    flags = {k: v.decode().strip() for k, v in meta.items()}
    require(flags.pop("CATEGORY") + "/" + flags.pop("PF") == CPV, "owner")
    return flags, sha(env), rows


def references(path):
    columns = ["cpv", "case_id", "inputs"]
    for batch in pq.ParquetFile(path).iter_batches(4096, columns=columns):
        groups = batch.column("inputs")
        items = groups.flatten()
        matches = pc.indices_nonzero(pc.equal(items.field("owner"), CPV))
        if not len(matches):
            continue
        parents = groups.value_parent_indices()
        for j in matches.to_pylist():
            item = items[j].as_py()
            link = item["path"]
            require(
                link in LINKS
                and item["real_path"] == REAL
                and item["sha256"] == LIB
                and json.loads(item["symlinks"])
                == [{"link": link, "target": Path(REAL).name}],
                "unexpected numactl input",
            )
            i = parents[j].as_py()
            yield {
                "consumer": batch.column("cpv")[i].as_py(),
                "case_id": batch.column("case_id")[i].as_py(),
                **item,
            }


def notices(root, out, archive):
    def save(name, data):
        (out / name).write_bytes(data)
        return {"path": "Numa/" + name, "sha256": sha(data)}

    names = [
        "LICENSE.GPL2",
        "LICENSE.LGPL2.1",
        "README.md",
        "libnuma.c",
        "distance.c",
        "syscall.c",
        "affinity.c",
        "numa.h",
    ]
    files = members(archive, {PF + "/" + n for n in names})
    upstream = []
    for name in names:
        data = files[PF + "/" + name]
        if name.endswith((".c", ".h")):
            # Preserve entire original comment blocks, including the interior SGI grant.
            blocks = [
                b for b in re.findall(rb"/\*.*?\*/", data, re.S) if b"Copyright" in b
            ]
            require(len(blocks) == (2 if name == "libnuma.c" else 1), name)
            upstream.extend(save(f"{name}.{i}.txt", b) for i, b in enumerate(blocks, 1))
        else:
            upstream.append(save(name, data))
    return {
        "license": "GPL-2",
        "restrict": "",
        "upstream": upstream,
        "texts": {n: save(n, (root / n).read_bytes()) for n in ("GPL-2", "LGPL-2.1")},
        "exceptions": [
            "Gentoo lists GPL-2. README and library headers specify LGPL v2.1. "
            "Review SGI's GPL v2 bitmask routines inside libnuma.c and relinking obligations. "
            "No separate linking exception assumed.",
            "README's STREAM publication terms concern numademo, outside this library mapping.",
        ],
    }


def extract(root, out):
    for name, digest in PINS.items():
        verify(root / name, digest)
    pins = json.loads((root / "provenance.json").read_bytes())
    require(pins["sources"] == SOURCES, "source revision")
    for name in (
        "objects",
        "invocations",
        "packages",
        "licenses",
        "src/sources",
        "src/configurations",
    ):
        key = name + ".parquet"
        verify(
            root / (key.replace("/", "-") if "/" in key else "root-" + key),
            pins["release_files"][key],
        )
    pilot = pq.read_table(root / "objects.parquet").to_pylist()
    require(
        all(CPV not in o["owners"] and o["sha256"] != LIB for o in pilot),
        "pilot overlap",
    )

    def rows(name):
        return pq.read_table(
            root / (name + ".parquet"), filters=[("cpv", "=", CPV)]
        ).to_pylist()

    flags, env_sha, objects = installed(root)
    (package,) = rows("root-packages")
    (license_row,) = rows("root-licenses")
    (source,) = rows("src-sources")
    (config,) = [c for c in rows("src-configurations") if c["use"] == flags["USE"]]
    require(
        package["tree_commit"] == pins["tree"]
        and package["use"] == flags["USE"]
        and package["restrict"] == ""
        and config["files"] == [source["file"]]
        and flags["LICENSE"]
        == package["license"]
        == license_row["license"]
        == source["license"]
        == "GPL-2",
        "inconsistent package metadata",
    )
    verify(root / Path(config["ebuild"]).name, config["ebuild_sha256"])
    archive = root / Path(source["file"]).name
    verify(archive, source["sha256"])
    require(archive.stat().st_size == source["size"], "archive size")
    deps = [
        d
        for group in pq.read_table(
            root / "root-runtime.parquet", columns=["dependencies"]
        )
        .column(0)
        .to_pylist()
        for d in group
        if d["cpv"] == CPV
    ]
    require(
        deps and all(d["sha256"] == DEP and d["use"] == flags["USE"] for d in deps),
        "runtime dependency mismatch",
    )
    inputs = list(references(root / "root-invocations.parquet"))
    require(inputs and {r["path"] for r in inputs} == set(LINKS), "missing inputs")
    out.mkdir(parents=True)
    folder = out / "Numa"
    folder.mkdir()
    owner = notices(root, folder, archive)
    recipe = {
        "cpv": CPV,
        "flags": flags,
        "location": "var/db/pkg/" + CPV,
        "build_environment_sha256": env_sha,
        "ebuild_sha256": config["ebuild_sha256"],
        "archives": [
            {
                "file": archive.name,
                "url": URL + source["file"],
                "size": source["size"],
                "sha256": source["sha256"],
            }
        ],
    }
    report = {
        "owner": CPV,
        "inputs": inputs,
        "objects": objects,
        "configuration": config,
        "sources": SOURCES,
        "tree": pins["tree"],
        "runtime_dependencies": len(deps),
        "patch": {"file": PATCH, "sha256": PINS[PATCH]},
        "redistributable": False,
    }
    for name, data in [
        ("base-recipes", [recipe]),
        ("evidence", {"owners": {CPV: owner}, "packages": {}}),
        ("mapping", report),
    ]:
        (out / (name + ".json")).write_text(
            json.dumps(data, sort_keys=True, indent=2) + "\n"
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    extract(args.root, args.out)
