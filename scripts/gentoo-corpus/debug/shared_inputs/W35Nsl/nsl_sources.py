"""Source and notice checks for the single libnsl release used by owner_nsl.py."""

import hashlib
import re

import pyarrow.parquet as pq

from base_evidence import URL, members, require, sha

PF = "libnsl-2.0.1"
CPV = "net-libs/" + PF
PACKAGE = "gentoo/net-libs/libnsl/"
EBUILD = PF + ".ebuild"
DIST = PF + ".tar.xz"
DIST_PATH = "distfiles/c4/" + DIST
SRC_URI = "https://github.com/thkukuk/libnsl/releases/download/v2.0.1/" + DIST
LICENSE = "LGPL-2.1+ BSD"
TEXTS = ("BSD", "LGPL-2.1")
PATCH = "libnsl-1.3.0-rpath.patch"
# These have no leading grant. yp.h and yppasswd.h identify rpcgen.
UNATTRIBUTED = (
    "src/libc-lock.h",
    "src/rpcsvc/yp_prot.h",
    "src/rpcsvc/yp.h",
    "src/rpcsvc/yppasswd.h",
)


def manifest_entry(manifest, kind, name, data):
    prefix = f"{kind} {name} "
    entries = [line for line in manifest.splitlines() if line.startswith(prefix)]
    expected = (
        f"{prefix}{len(data)} BLAKE2B {hashlib.blake2b(data).hexdigest()} "
        f"SHA512 {hashlib.sha512(data).hexdigest()}"
    )
    require(entries == [expected], f"Manifest mismatch for {kind} {name}")


def one(path, columns=None):
    rows = pq.read_table(path, columns=columns, filters=[("cpv", "=", CPV)]).to_pylist()
    require(len(rows) == 1, f"expected one {CPV} row in {path.name}")
    return rows[0]


def build_list(makefile, variable):
    # Only literal lists from this pinned src/Makefile.am. Never invoke make.
    joined = makefile.decode().replace("\\\n", " ")
    (value,) = re.findall(rf"^{variable} = (.+)$", joined, re.M)
    names = value.split()
    require(
        names
        and len(set(names)) == len(names)
        and all(re.fullmatch(r"(?:rpcsvc/)?[\w-]+\.[chx]", n) for n in names),
        f"invalid {variable}",
    )
    return ["src/" + name for name in names]


def sources(root, sums, package, inherited):
    source = one(root / "sources.parquet")
    config = one(root / "configurations.parquet")
    require(
        config["files"] == [DIST_PATH]
        and source["file"] == DIST_PATH
        and source["sha256"] == sums[DIST_PATH]
        and source["license"] == LICENSE
        and config["use"] == package["use"]
        and config["base_recipe"] is False
        and config["ebuild"] == PACKAGE + EBUILD
        and config["ebuild_sha256"] == sums[PACKAGE + EBUILD],
        "source or configuration mismatch",
    )
    variants = pq.read_table(root / "variants.parquet", filters=[("cpv", "=", CPV)])
    require(not len(variants), "unexpected build variant")

    verified = {}

    def read(path):
        data = (root / path).read_bytes()
        require(sha(data) == sums[path], f"SHA-256 mismatch: {path}")
        verified[path] = sums[path]
        return data

    manifest = read(PACKAGE + "Manifest").decode()
    dist = read(DIST_PATH)
    require(len(dist) == source["size"], "source size mismatch")
    manifest_entry(manifest, "DIST", DIST, dist)
    ebuild = read(PACKAGE + EBUILD)
    manifest_entry(manifest, "EBUILD", EBUILD, ebuild)
    manifest_entry(manifest, "MISC", "metadata.xml", read(PACKAGE + "metadata.xml"))
    manifest_entry(manifest, "AUX", PATCH, read(PACKAGE + "files/" + PATCH))
    require(
        PATCH.encode() not in ebuild and b"PATCHES=" not in ebuild, "unexpected patch reference"
    )
    for name in inherited.split():
        read(f"gentoo/eclass/{name}.eclass")
    texts = {name: read("gentoo/licenses/" + name) for name in TEXTS}

    archive = root / DIST_PATH
    make = members(archive, {PF + "/src/Makefile.am"})[PF + "/src/Makefile.am"]
    units = build_list(make, "libnsl_la_SOURCES")
    headers = build_list(make, "rpcsvc_HEADERS")
    internal = build_list(make, "noinst_HEADERS")
    names = [
        "README",
        "NEWS",
        "COPYING",
        "AUTHORS",
        "Makefile.am",
        "src/Makefile.am",
        "src/libnsl.map",
        "libnsl.pc.in",
        *units,
        *headers,
        *internal,
    ]
    files = members(archive, {PF + "/" + name for name in names})
    require(len(files) == len(names), "incomplete libnsl archive")
    upstream = {n: files[PF + "/" + n] for n in names}
    require(upstream["AUTHORS"] == b"", "expected empty AUTHORS")
    record = dict(
        archive=source,
        configuration=config,
        files=verified,
        variants=[],
        empty_members=["AUTHORS"],
        no_leading_grant=UNATTRIBUTED,
        auxiliary_patch_without_ebuild_reference=PATCH,
        archive_members={PF + "/" + n: sha(data) for n, data in upstream.items()},
        library_sources=units,
        installed_interfaces=headers,
        internal_headers=internal,
    )
    return record, upstream, texts, ebuild


def excerpt(name, data):
    if name.endswith("Makefile.am"):
        return data[: data.index(b"\n#\n", data.index(b"Author:")) + 3]
    if not name.endswith((".c", ".h", ".x")):
        return data
    # The modifier credit in yp_xdr.c and RPC identifiers precede the grants.
    match = re.match(rb"(?:/\*.*?\*/\s*)+", data, re.S)
    require(match and b"Copyright" in match[0], f"missing notice in {name}")
    return match[0]


def notices(upstream, texts, out):
    def save(name, data):
        require(data.strip() and b"\0" not in data, f"invalid notice {name}")
        path = "W35Nsl/" + name
        dest = out / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
        return dict(path=path, sha256=sha(data))

    items = []
    for name, data in upstream.items():
        if name in ("AUTHORS", "src/libnsl.map", "libnsl.pc.in", *UNATTRIBUTED):
            continue
        raw = excerpt(name, data)
        # review_notices displays only basenames. Distinguish both Makefiles.
        dest = "src-Makefile.am" if name == "src/Makefile.am" else name
        item = save(PF + "/" + dest, raw)
        item.update(
            archive=DIST, member=PF + "/" + name, member_sha256=sha(data), prefix_bytes=len(raw)
        )
        items.append(item)
    generic = {}
    for name in TEXTS:
        path = "gentoo/licenses/" + name
        generic[name] = dict(save(path, texts[name]), url=URL + path)
    return dict(
        license=LICENSE,
        restrict="",
        texts=generic,
        upstream=items,
        redistributable=False,
        exceptions=[
            "Kukuk specifies LGPL version 2.1. Check Gentoo's plus separately "
            "from the FSF 2.1-or-later wording in ypclnt.h.",
            "Keep Oracle's binary attribution, disclaimer and non-endorsement terms "
            "and Kukuk's modification credit. The generic BSD template has placeholders.",
            "Review LGPL source and relinking obligations. No linking exception assumed.",
        ],
    )
