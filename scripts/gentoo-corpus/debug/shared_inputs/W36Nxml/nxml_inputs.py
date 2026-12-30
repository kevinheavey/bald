"""Read the three pinned manifests and only the relevant release pack ranges."""

import subprocess
import sys
import tarfile
import tempfile
from pathlib import Path

import pyarrow.parquet as pq

DEBUG = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(DEBUG))
import validate
from base_evidence import verify
from pilot.wave32part05 import extract05
from review_owners import parse, require, sha, unique

CPV = "net-libs/libnxml-0.18.6"
PF = CPV.split("/")[1]
MRSS = "net-libs/libmrss-0.19.4"
TAIL = "net-news/rsstail-2.2"
LIB = "/usr/lib64/libnxml.so"
REAL = LIB + ".0.18.6"
SONAME = "libnxml.so.0"
TREE = validate.PINS["tree"]
USE = "abi_x86_64 amd64 elibc_glibc kernel_linux"
INHERITED = "gnuconfig toolchain-funcs libtool autotools"
RELEASE = "74401795299e7be1654b8dd0f72a8b41ab0f639e"
ROOT = extract05.REPO + "/resolve/" + RELEASE
PILOT = ROOT + "/gentoo-debug/recovery-20261230/w001/part-01"
PILOT_SHA = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"
SOURCE = extract05.SOURCE
PACKAGE = "gentoo/net-libs/libnxml/"
EBUILD = PACKAGE + PF + ".ebuild"
DIST = "distfiles/9e/" + PF + ".tar.gz"
# Full inclusive HTTPS ranges including the first tar header. Pin even the
# unused bytes between objects, then check offsets and uncompressed bytes.
RANGES = {
    "00147.337926144-338108324": "90adb7fa2122c7651548c21f416b786447805cf9d287d2768dc7e45dc729f338",
    "00147.345170944-345291812": "7c5e588fdd12c13c8e009aee8abe60c2a9b1a026fbbf558b241ab628bce6d5dc",
    "00155.106445312-106543037": "fe0f30ef56e402c543056097c53834967898822abc69abd9a456d3421f6201bc",
}
# This dependency and its library have packages=2 but shared=false.
DEPENDENCY = "40ab42a66c1cc2d0788e678328896b9127d879bd47ab2b3dda2a6de4780e287d"
LIB_SHA = "6b39361118b4bbc1a378b36c6b10048a243cd9ca14580ac1e10cf51621702e20"


def cached(path, url, digest, fetch, span=None):
    require(not path.is_symlink(), f"symlink in cache: {path}")
    if fetch and not path.exists():
        path.parent.mkdir(parents=True, exist_ok=True)
        command = ["curl", "-qfsSL", "--proto", "=https", "--retry", "3"]
        if span:
            start, end = map(int, span.split("-"))
            command += ["--range", span, "--max-filesize", str(end - start + 1)]
        with tempfile.TemporaryDirectory(dir=path.parent) as tmp:
            partial = Path(tmp) / "download"
            subprocess.run([*command, url, "-o", partial], check=True)
            verify(partial, digest)
            partial.rename(path)
    else:
        verify(path, digest)
    return path


def manifest(directory, url, digest, fetch):
    path = cached(directory / "SHA256SUMS", url + "/SHA256SUMS", digest, fetch)
    return unique(line.split("  ", 1)[::-1] for line in path.read_text().splitlines())


def prepare(cache, fetch):
    """Authenticate metadata before parsing Parquet or using any recorded path."""
    pilot = cache / "pilot"
    files = manifest(pilot, PILOT, PILOT_SHA, fetch)
    for name, digest in files.items():
        cached(pilot / name, PILOT + "/" + name, digest, fetch)
    pins = parse((pilot / "provenance.json").read_bytes())
    release = pins["release_files"]
    require(pins["sources"] == SOURCE.rsplit("/", 1)[1] and pins["tree"] == TREE, "pilot pins")
    indexes = {}
    for prefix, url, names in (
        ("", ROOT, ["invocations", "objects", "packages", "licenses", "runtime"]),
        ("src/", SOURCE, ["sources", "configurations", "variants"]),
    ):
        directory = cache / prefix
        key = prefix + "SHA256SUMS"
        hashes = manifest(directory, url, release[key], fetch)
        indexes[key] = release[key]
        wanted = [name + ".parquet" for name in names]
        if prefix:
            wanted += [
                DIST,
                EBUILD,
                PACKAGE + "Manifest",
                PACKAGE + "metadata.xml",
                "gentoo/licenses/LGPL-2.1",
                "gentoo/licenses/LGPL-2",
                *(f"gentoo/eclass/{name}.eclass" for name in INHERITED.split()),
            ]
            require(not any(p.startswith(PACKAGE + "files/") for p in hashes), "unexpected patches")
        for name in wanted:
            digest = hashes[name]
            require(release.get(prefix + name, digest) == digest, f"pilot mismatch: {name}")
            cached(directory / name, url + "/" + name, digest, fetch)
            indexes[prefix + name] = digest
    summary = validate.validate(
        pilot, PILOT_SHA, cache / "src/sources.parquet", cache / "objects.parquet"
    )
    cases = validate.table(pilot, "invocations")
    items = [i for row in cases for i in row["inputs"]]
    require(
        all(
            CPV != row["cpv"]
            for key in ("packages", "licenses", "sources")
            for row in validate.table(pilot, key)
        )
        and all(CPV != row["cpv"] for row in parse((pilot / "base-recipes.json").read_bytes()))
        and all(
            CPV not in row["owners"] and row["sha256"] != LIB_SHA
            for row in validate.table(pilot, "objects")
        )
        and all(i["owner"] != CPV and i["sha256"] != LIB_SHA for i in items),
        "unexpected pilot overlap",
    )
    for key, digest in RANGES.items():
        pack, span = key.split(".")
        cached(cache / "ranges" / key, f"{ROOT}/data/pack-{pack}.tar", digest, fetch, span)
    return {
        "root": ROOT,
        "sources": SOURCE,
        "tree": TREE,
        "release": pins["release"],
        "pilot": dict(url=PILOT, manifest=PILOT_SHA, inputs=len(items), owner_matches=0, **summary),
        "base_tar_sha256": pins["base_tar_sha256"],
        "files": indexes,
        "ranges": RANGES,
    }


def rows(cache, table, cpvs=(CPV,), columns=None):
    return pq.read_table(
        cache / (table + ".parquet"), columns=columns, filters=[("cpv", "in", list(cpvs))]
    ).to_pylist()


def unpack_member(data, start, row):
    digest = row["sha256"]
    offset = row["offset"] - start
    end = offset + row["stored_size"]
    require(512 <= offset < end <= len(data), f"outside pack range: {digest}")
    info = tarfile.TarInfo.frombuf(data[offset - 512 : offset], "utf-8", "strict")
    require(
        info.isfile() and info.name == digest + ".zst" and info.size == row["stored_size"],
        f"tar header mismatch: {digest}",
    )
    raw = validate.decode_member(data[offset:end], row["size"])
    require(len(raw) == row["size"] and sha(raw) == digest, f"object mismatch: {digest}")
    return raw


def objects(cache, wanted):
    table = pq.read_table(cache / "objects.parquet", filters=[("sha256", "in", sorted(wanted))])
    index = validate.index(table.to_pylist(), "sha256")
    require(index.keys() == wanted, "missing release objects")
    data = {}
    for key in RANGES:
        pack, span = key.split(".")
        start, end = map(int, span.split("-"))
        blob = (cache / "ranges" / key).read_bytes()
        require(len(blob) == end - start + 1, "wrong range length")
        for digest, row in index.items():
            if row["pack"] == f"data/pack-{pack}.tar" and start <= row["offset"] <= end:
                data[digest] = unpack_member(blob, start, row)
    require(data.keys() == wanted, "object outside pinned ranges")
    return index, data
