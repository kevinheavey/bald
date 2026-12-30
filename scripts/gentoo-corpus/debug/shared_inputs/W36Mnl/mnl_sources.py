"""Check the libmnl source selection and reuse wave 30 part 6 for this CPV only."""

import sys
from pathlib import Path

import pyarrow.parquet as pq

DEBUG = str(Path(__file__).resolve().parents[2])
if DEBUG not in sys.path:
    sys.path.insert(0, DEBUG)
import base_evidence
import validate
from base_evidence import require, sha, verify
from pilot.wave30part6 import extract_wave30part6 as wave
from review_owners import parse, unique

CP = "net-libs/libmnl"
PF = "libmnl-1.0.5"
CPV = "net-libs/" + PF
DIST = PF + ".tar.bz2"
EBUILD = PF + ".ebuild"
LICENSE = "LGPL-2.1"
USE = "abi_x86_64 amd64 elibc_glibc kernel_linux"
G20 = "gentoo-debug/wave-20261228/g20"
G20_SUM = "8db9dcb090b5f037e6f8ebb8247e56333fc991ca721689db4304fdc4e4856e4c"
PACKAGE = "gentoo/" + CP + "/"
ECLASSES = ("eapi9-pipestatus", "verify-sig")
UNITS = ("socket", "callback", "nlmsg", "attr")
HEADER = "include/libmnl/libmnl.h"
SCRIPT = "src/libmnl.map"


def checked_files(folder, pin, names):
    path = folder / "SHA256SUMS"
    verify(path, pin)
    sums = unique(line.split("  ", 1)[::-1] for line in path.read_text().splitlines())
    for name in names:
        verify(folder / name, sums[name])
    return {name: sums[name] for name in names}


def check_cache(root):
    pilot = root / "pilot"
    report = validate.validate(
        pilot, wave.PART_SUM, root / "src/sources.parquet", root / "objects.parquet"
    )
    require(report == {"packages": 2, "cases": 2, "objects": 20, "direct": 2}, "pilot coverage")
    pins = parse((pilot / "provenance.json").read_bytes())
    release = pins["release_files"]
    tables = ["invocations.parquet", "objects.parquet", "licenses.parquet"]
    g20 = checked_files(
        root / "g20",
        G20_SUM,
        [
            *tables,
            "base-recipes.json",
            "provenance.json",
            "data/pack-00000.tar",
        ],
    )
    other = parse((root / "g20/provenance.json").read_bytes())
    require(
        other["source_release"] == pins["sources"] == base_evidence.SOURCES
        and all(pins[k] == other[k] for k in ("tree", "tree_archive_sha256", "base_tar_sha256")),
        "different debug builds",
    )
    main = checked_files(
        root,
        release["SHA256SUMS"],
        [
            *tables,
            "packages.parquet",
            "runtime.parquet",
            "data/pack-00004.tar",
        ],
    )
    target = wave.TARGETS[CPV]
    src = checked_files(
        root / "src",
        release["src/SHA256SUMS"],
        [
            "configurations.parquet",
            "sources.parquet",
            "variants.parquet",
            target["file"],
            "gentoo/licenses/" + LICENSE,
            *(PACKAGE + name for name in ("Manifest", EBUILD, "metadata.xml")),
            *(f"gentoo/eclass/{name}.eclass" for name in ECLASSES),
        ],
    )
    for name, digest in release.items():
        if not name.endswith("SHA256SUMS"):
            actual = src[name[4:]] if name.startswith("src/") else main[name]
            require(actual == digest, f"pilot pin mismatch: {name}")
    require(
        main["runtime.parquet"] == other["release_files"]["runtime.parquet"]
        and src["variants.parquet"] == other["source_indexes"]["variants.parquet"],
        "supplementary indexes",
    )
    verify(root / "base.tar", pins["base_tar_sha256"])
    return {
        "revision": wave.PUBLIC,
        "pilot": wave.PART,
        "pilot_manifest": wave.PART_SUM,
        "pilot_counts": report,
        "release": pins["release"],
        "tree": pins["tree"],
        "sources": pins["sources"],
        "sources_manifest": release["src/SHA256SUMS"],
        "manifest": release["SHA256SUMS"],
        "base_tar_sha256": pins["base_tar_sha256"],
        "files": main,
        "source_files": src,
        "debug_part": G20,
        "debug_manifest": G20_SUM,
        "debug_files": g20,
    }


def rows(folder, table, columns=None, cpv=CPV):
    return pq.read_table(
        folder / (table + ".parquet"), filters=[("cpv", "=", cpv)], columns=columns
    ).to_pylist()


def sources(root, pins):
    src = root / "src"
    target = wave.TARGETS[CPV]
    [archive] = rows(src, "sources")
    [config] = rows(src, "configurations")
    require(
        archive == {k: target[k] for k in ("file", "size", "sha256", "license")} | {"cpv": CPV}
        and target["root"] == PF
        and Path(archive["file"]).name == DIST
        and archive["license"] == LICENSE
        and not rows(src, "variants")
        and config["use"] == USE
        and config["base_recipe"] is False
        and config["ebuild"] == PACKAGE + EBUILD
        and config["ebuild_sha256"] == pins["source_files"][PACKAGE + EBUILD]
        and config["files"] == [archive["file"]],
        "source configuration or archive mismatch",
    )
    recipe = (src / config["ebuild"]).read_bytes()
    manifest = (src / PACKAGE / "Manifest").read_text()
    data = (src / archive["file"]).read_bytes()
    require(len(data) == archive["size"] and sha(data) == archive["sha256"], "archive identity")
    wave.pilot.check_manifest(manifest, "DIST", DIST, data)
    wave.pilot.check_manifest(manifest, "EBUILD", EBUILD, recipe)
    wave.pilot.check_manifest(
        manifest, "MISC", "metadata.xml", (src / PACKAGE / "metadata.xml").read_bytes()
    )
    require(
        b'LICENSE="LGPL-2.1"' in recipe.splitlines()
        and b"inherit verify-sig" in recipe.splitlines()
        and b'SLOT="0/0.2.0"' in recipe.splitlines()
        and b"if use examples; then" in recipe,
        "unexpected ebuild",
    )
    [package] = rows(
        root,
        "packages",
        [
            "cp",
            "cpv",
            "keyword",
            "build_ok",
            "lld_exit",
            "slot",
            "use",
            "iuse",
            "license",
            "restrict",
            "tree_commit",
            "cflags",
            "cxxflags",
            "ldflags",
            "package_use",
            "accept_keywords",
        ],
    )
    require(
        package["cp"] == CP
        and package["tree_commit"] == pins["tree"]
        and package["build_ok"]
        and package["lld_exit"] == 0
        and package["keyword"] == "amd64"
        and package["slot"] == "0/0.2.0"
        and package["use"] == USE
        and package["iuse"] == "examples verify-sig"
        and package["license"] == LICENSE
        and package["restrict"] == "",
        "release package metadata",
    )
    for folder, uses in [
        (root, ["input", "runtime", "target"]),
        (root / "g20", ["input", "runtime"]),
    ]:
        [license_row] = rows(folder, "licenses")
        require(
            license_row["license"] == LICENSE
            and license_row["license_variants"] == [LICENSE]
            and sorted(license_row["uses"]) == uses,
            "license inventory",
        )
    names = [
        "README",
        HEADER,
        SCRIPT,
        "src/Makefile.am",
        "Make_global.am",
        "configure.ac",
        "include/libmnl/Makefile.am",
        "include/linux/Makefile.am",
        "include/linux/netlink.h",
        "include/linux/socket.h",
        "include/linux/netfilter/nfnetlink_conntrack.h",
        "include/linux/netfilter/Makefile.am",
        "src/internal.h",
        "libmnl.pc.in",
    ]
    members = base_evidence.members(src / archive["file"], {PF + "/" + n for n in names})
    files = {n: members[PF + "/" + n] for n in names}
    units = b" ".join(u.encode() + b".c" for u in UNITS)
    require(
        b"lib_LTLIBRARIES = libmnl.la\n" in files["src/Makefile.am"]
        and b"libmnl_la_SOURCES = " + units + b" internal.h libmnl.map\n"
        in files["src/Makefile.am"]
        and b"LIBVERSION=2:0:2\n" in files["Make_global.am"]
        and b"AC_DISABLE_STATIC\n" in files["configure.ac"]
        and b"pkginclude_HEADERS = libmnl.h\n" in files["include/libmnl/Makefile.am"]
        and b"noinst_HEADERS = netlink.h socket.h\n" in files["include/linux/Makefile.am"]
        and b"noinst_HEADERS = nfnetlink_conntrack.h\n"
        in files["include/linux/netfilter/Makefile.am"],
        "library source or install rules",
    )
    return (
        {
            "archive": archive,
            "configuration": config,
            "package": package,
            "members": {PF + "/" + k: sha(v) for k, v in files.items()},
        },
        files,
        data,
    )


def notices(root, data, readme):
    files = {}

    def record(name, blob):
        path = "W36Mnl/" + name
        require(files.setdefault(path, blob) == blob, "conflicting notice")
        return {"path": path, "sha256": sha(blob)}

    # Keep the example dedications as separate context. These are not part of libmnl.so.
    items, provenance = wave.selections(data, wave.TARGETS[CPV], record)
    examples = [item for item in items if "/examples/" in item["path"]]
    upstream = [item for item in items if item not in examples]
    upstream.append(record(PF + "/README", readme))
    for name in UNITS:
        digest = provenance[f"{PF}/src/{name}.c"]["excerpts"]["1-8"]
        [item] = [i for i in upstream if i["sha256"] == digest]
        header = files[item["path"]]
        require(
            b"Pablo Neira Ayuso" in header
            and b"either version 2.1" in header
            and b"any later version." in header
            and header.endswith(b"*/\n"),
            "incomplete source grant",
        )
    require(
        len(provenance) == 25
        and len(examples) == 2
        and len(upstream) == 4
        and all(b"public domain" in files[i["path"]] for i in examples),
        "unexpected notice selection",
    )
    text = (root / "src/gentoo/licenses" / LICENSE).read_bytes()
    require(text == (root / "pilot/notices/LGPL-2.1.txt").read_bytes(), "generic license mismatch")
    owner = {
        "license": LICENSE,
        "restrict": "",
        "redistributable": False,
        "upstream": upstream,
        "texts": {LICENSE: record("LGPL-2.1.txt", text)},
        "exceptions": [
            wave.TARGETS[CPV]["review"],
            "callback.c, nlmsg.c and socket.c share a credit. Retain both date ranges, COPYING and README.",
            (
                "Review unmarked headers, build helpers, attribution, source and relinking obligations. "
                "No special linking exception assumed."
            ),
            (
                "Base ebuild differs in year and KEYWORDS. Historical eclasses and exact compiled "
                "source bytes remain unverified."
            ),
        ],
    }
    return owner, {"selections": provenance, "examples_only": examples}, files
