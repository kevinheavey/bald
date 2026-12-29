"""Recover private evidence for the shared release libcurl only."""

import argparse
import bz2
import hashlib
import json
import sys
import tarfile
from collections import Counter
from pathlib import Path

import pyarrow.compute as pc
import pyarrow.parquet as pq
import zstandard

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from base_evidence import SOURCES, members, require, sha, verify

CPV = "net-misc/curl-8.23.0-r1"
LIB = "/usr/lib64/libcurl.so"
REAL = LIB + ".4.8.0"
DIGEST = "982cd519891785e185fdd156555c3d033fa66a6f70263bac495980cf32a91765"
PILOT = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"
ARCHIVE = "curl-8.23.0.tar.xz"
EBUILD = "curl-8.23.0-r1.ebuild"
TREE = "b5d71eed0fe7ca5a73fdde41deb3c9646cf693f4"
PATCHES = {
    "curl-prefix-6.patch": "e34b3547c2ac95b5600ed2ea917d2e8d5358b84ea83e25c6fdb7627976c89ef9",
    "curl-respect-cflags-3.patch": "b87bf2c491b057bc5af5258fffcf72d7c5e86b03218f497f097eeca845c0bc0d",
    "curl-8.23.0-alive-checks.patch": "1fd456b3679db612a4ec3b75513d55ad624433bc1c98a066891f4b2f79aebc3d",
}
# Inclusive source lines, or the entire member.
EXCERPTS = {
    "COPYING": None,
    "docs/THANKS": None,
    "lib/curlx/inet_ntop.c": (1, 18),
    "lib/curlx/inet_pton.c": (1, 19),
    "lib/md4.c": (206, 231),
    "lib/md5.c": (242, 267),
}


def manifest(path, digest):
    verify(path, digest)
    return {
        p: h for h, p in (line.split("  ", 1) for line in path.read_text().splitlines())
    }


def release(root):
    part = manifest(root / "SHA256SUMS", PILOT)
    verify(root / "provenance.json", part["provenance.json"])
    pins = json.loads((root / "provenance.json").read_bytes())
    require(pins["sources"] == SOURCES, "source revision")
    hashes = pins["release_files"]
    for name in ("invocations.parquet", "objects.parquet", "licenses.parquet"):
        verify(root / ("root-" + name), hashes[name])
    verify(root / "base.tar", pins["base_tar_sha256"])
    verify(root / "src.parquet", hashes["src/sources.parquet"])
    require(not package_rows(root / "src.parquet"), "unexpected source listing")
    sums = manifest(root / "src-sums", hashes["src/SHA256SUMS"])
    for token in ("BSD", "curl", "ISC"):
        verify(root / token, sums["gentoo/licenses/" + token])


def package_rows(path):
    return pq.read_table(path, filters=[("cpv", "=", CPV)]).to_pylist()


def shared_inputs(root):
    objects = pq.read_table(
        root / "root-objects.parquet", filters=[("sha256", "=", DIGEST)]
    )
    (obj,) = objects.to_pylist()
    require(obj["shared"], "expected shared libcurl")
    data = (root / "obj.zst").read_bytes()
    require(len(data) == obj["stored_size"], "compressed length")
    library = zstandard.ZstdDecompressor().decompress(data, max_output_size=obj["size"])
    require(len(library) == obj["size"] and sha(library) == DIGEST, "release object")

    counts = Counter()
    cases = {}
    index = pq.ParquetFile(root / "root-invocations.parquet")
    for batch in index.iter_batches(4096, columns=["case_id", "inputs"]):
        inputs = batch.column(1)
        flat = pc.list_flatten(inputs)
        selected = pc.and_(
            pc.equal(flat.field("sha256"), DIGEST), pc.equal(flat.field("owner"), CPV)
        )
        parents = pc.list_parent_indices(inputs).filter(selected)
        for case, item in zip(
            batch.column(0).take(parents).to_pylist(),
            flat.filter(selected).to_pylist(),
            strict=True,
        ):
            name = item["path"]
            link = LIB + ".4" if name == LIB + ".4" else LIB
            require(
                item["real_path"] == REAL
                and item["size"] == len(library)
                and json.loads(item["symlinks"])
                == [{"link": link, "target": Path(REAL).name}],
                "unexpected libcurl input",
            )
            counts[name] += 1
            cases.setdefault(case, {})[name] = CPV
    require(counts, "no shared references")
    return library, {"object": obj, "paths": counts, "case_input_owners": cases}


def installed(root, library):
    location = "var/db/pkg/" + CPV
    flags = [
        "LICENSE",
        "RESTRICT",
        "USE",
        "INHERITED",
        "CFLAGS",
        "CXXFLAGS",
        "BINPKGMD5",
    ]
    names = flags + [EBUILD, "environment.bz2", "CONTENTS"]
    files = members(root / "base.tar", {location + "/" + n for n in names} | {REAL[1:]})
    require(files[REAL[1:]] == library, "base library mismatch")
    vdb = {n: files[location + "/" + n] for n in names}
    records = [line.rsplit(" ", 1)[0] for line in vdb["CONTENTS"].decode().splitlines()]
    md5 = hashlib.md5(library, usedforsecurity=False).hexdigest()
    require(f"obj {REAL} {md5}" in records, "installed file ownership")
    for link in (LIB, LIB + ".4"):
        require(f"sym {link} -> {Path(REAL).name}" in records, "installed alias")
    env = bz2.decompress(vdb["environment.bz2"]).splitlines()
    require(
        b'declare -x A="curl-8.23.0.tar.xz"' in env
        and b'declare RESTRICT="test"' in env,
        "saved environment",
    )
    verify(root / "match" / EBUILD, sha(vdb[EBUILD]))
    values = {n: vdb[n].decode().strip() for n in flags}
    (license_row,) = package_rows(root / "root-licenses.parquet")
    require(
        values["LICENSE"] == license_row["license"] == "BSD curl ISC"
        and values["RESTRICT"] == "test"
        and "test" not in values["USE"].split(),
        "installed terms",
    )
    return {
        "cpv": CPV,
        "location": location,
        "flags": values,
        "build_environment_sha256": sha(vdb["environment.bz2"]),
        "ebuild_sha256": sha(vdb[EBUILD]),
    }


def source(root):
    tree = root / "match"
    verify(
        tree / "Manifest",
        "4ea3be85119bccffdc13e843dff65ce5930509b17d9ed60e1a52af478d9e7bd7",
    )
    for name, digest in PATCHES.items():
        verify(tree / name, digest)
    path = root / "curl.tar.xz"
    data = path.read_bytes()
    entry = (
        f"DIST {ARCHIVE} {len(data)} BLAKE2B {hashlib.blake2b(data).hexdigest()} "
        f"SHA512 {hashlib.sha512(data).hexdigest()}"
    )
    require(entry in (tree / "Manifest").read_text().splitlines(), "DIST mismatch")
    return {
        "file": ARCHIVE,
        "url": "https://curl.se/download/" + ARCHIVE,
        "size": len(data),
        "sha256": sha(data),
    }


def attributions(path):
    """Retain file-level credits even for optional backends pending review."""
    lines = []
    with tarfile.open(path) as tar:
        for entry in tar:
            if (
                not entry.isfile()
                or not entry.name.startswith(
                    ("curl-8.23.0/lib/", "curl-8.23.0/include/")
                )
                or not entry.name.endswith((".c", ".h"))
            ):
                continue
            credits = [
                line
                for line in tar.extractfile(entry)
                if b"copyright (c)" in line.lower()
            ]
            if credits:
                lines.extend([entry.name.encode() + b"\n", *credits, b"\n"])
    return b"".join(lines)


def notices(root, out, flags):
    def save(name, data):
        (out / name).write_bytes(data)
        return {"path": name, "sha256": sha(data)}

    texts = {n: save(n, (root / n).read_bytes()) for n in ("BSD", "curl", "ISC")}
    prefix = "curl-8.23.0/"
    files = members(root / "curl.tar.xz", {prefix + n for n in EXCERPTS})
    upstream = [save("curl-file-credits.txt", attributions(root / "curl.tar.xz"))]
    for name, lines in EXCERPTS.items():
        data = files[prefix + name]
        if lines:
            data = b"".join(data.splitlines(keepends=True)[lines[0] - 1 : lines[1]])
        upstream.append(save(Path(name).name, data))
    return {
        "license": flags["LICENSE"],
        "restrict": flags["RESTRICT"],
        "texts": texts,
        "upstream": upstream,
        "exceptions": [
            "Check curl non-endorsement and the two ISC notices.",
            "Check MD4/MD5 fallback inclusion and Peslyak dedication with alternate terms.",
            "BSD-4 is test-conditional in the ebuild. Test USE is off.",
        ],
    }


def extract(root, out):
    release(root)
    library, mapping = shared_inputs(root)
    recipe = installed(root, library)
    recipe["archives"] = [source(root)]
    mapping.update(
        owner=CPV,
        matching_tree=TREE,
        patches=PATCHES,
        real_path=REAL,
        installed_links=[LIB, LIB + ".4"],
        review_required=True,
    )
    out.mkdir(parents=True)
    (out / "sources").mkdir()
    owner = notices(root, out / "sources", recipe["flags"])
    evidence = {"owners": {CPV: owner}, "packages": {}}
    for name, value in [
        ("base-recipes", [recipe]),
        ("evidence", evidence),
        ("ownership", mapping),
    ]:
        (out / (name + ".json")).write_text(
            json.dumps(value, indent=2, sort_keys=True) + "\n"
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    extract(args.root, args.out)
