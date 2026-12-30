"""Verify the Gentoo recipe and recover private notices with wave 32 part 05."""

import hashlib
import io
import re
import tarfile
from xml.etree import ElementTree

from nxml_inputs import (
    CPV,
    DIST,
    EBUILD,
    PACKAGE,
    PF,
    SOURCE,
    USE,
    extract05,
    require,
    rows,
    sha,
    unique,
)

TAG = "a1b63cf1db05dc861f55e7a5a39300dbd408cac6"
LICENSE = "LGPL-2.1+"
TARBALL = PF + ".tar.gz"
SRC_URI = "https://github.com/bakulf/libnxml/archive/refs/tags/0.18.6.tar.gz -> " + TARBALL


def check_manifest(manifest, kind, name, data):
    """The tree and binary package Manifests order the two hashes differently."""
    matches = [
        line.split() for line in manifest.decode().splitlines() if line.split()[:2] == [kind, name]
    ]
    require(len(matches) == 1 and len(matches[0]) == 7, f"missing or duplicate {kind} {name}")
    _, _, size, a, x, b, y = matches[0]
    require(
        size == str(len(data))
        and {a: x, b: y}
        == {
            "BLAKE2B": hashlib.blake2b(data).hexdigest(),
            "SHA512": hashlib.sha512(data).hexdigest(),
        },
        f"Manifest mismatch: {name}",
    )


def source(cache):
    src = cache / "src"
    [target] = [row for row in extract05.TARGETS if row["cpv"] == CPV]
    [archive] = rows(cache, "src/sources")
    [config] = rows(cache, "src/configurations")
    ebuild = (src / EBUILD).read_bytes()
    data = (src / DIST).read_bytes()
    require(
        archive == {key: target[key] for key in archive}
        and archive["file"] == DIST
        and archive["license"] == LICENSE
        and archive["size"] == len(data)
        and archive["sha256"] == sha(data)
        and config
        == {
            "cpv": CPV,
            "use": USE,
            "base_recipe": False,
            "files": [DIST],
            "ebuild": EBUILD,
            "ebuild_sha256": sha(ebuild),
        }
        and not rows(cache, "src/variants"),
        "source index or configuration mismatch",
    )
    manifest = (src / PACKAGE / "Manifest").read_bytes()
    check_manifest(manifest, "DIST", TARBALL, data)
    check_manifest(manifest, "EBUILD", PF + ".ebuild", ebuild)
    metadata = (src / PACKAGE / "metadata.xml").read_bytes()
    check_manifest(manifest, "MISC", "metadata.xml", metadata)
    xml = ElementTree.fromstring(metadata)
    upstream = xml.findtext("upstream/remote-id[@type='github']")
    require(
        upstream == "bakulf/libnxml"
        and xml.findtext("upstream/maintainer/name") == "Andrea Marchesini",
        "metadata.xml",
    )
    with tarfile.open(fileobj=io.BytesIO(data), mode="r:gz") as tar:
        require(tar.pax_headers.get("comment") == TAG, "upstream tag mismatch")
        files = unique(
            (m.name.removeprefix(PF + "/"), tar.extractfile(m).read()) for m in tar if m.isfile()
        )
    recipe = {"file": TARBALL, "sha256": sha(data), "size": len(data), "url": SOURCE + "/" + DIST}
    info = {
        "configuration": config,
        "archive": recipe,
        "index": archive,
        "tag": TAG,
        "github": upstream,
        "members_sha256": target["members_sha256"],
    }
    return target, data, files, ebuild, info


def build_rules(files):
    """Check the literal lists from this archive without interpreting make or m4."""
    makefile = files["src/Makefile.am"].decode().replace("\\\n", "")
    programs = files["test/Makefile.am"].decode()

    def words(text, key):
        [value] = re.findall("^" + key + " = (.+)$", text, re.MULTILINE)
        return value.split()

    library = words(makefile, "libnxml_la_SOURCES")
    examples = words(programs, "noinst_PROGRAMS")
    check = words(programs, "check_PROGRAMS")
    require(
        len(library) == 12
        and sorted(library)
        == sorted(name[4:] for name in files if name.startswith("src/") and name.endswith(".c"))
        and words(makefile, "lib_LTLIBRARIES") == ["libnxml.la"]
        and words(makefile, "inc_DATA") == ["nxml.h"]
        and examples == ["parser", "write", "namespace"]
        and check == ["new", "easy", "test_base"]
        and all(
            words(programs, name + "_SOURCES") == [name + ".c"]
            and words(programs, name + "_LDADD") == ["../src/libnxml.la"]
            for name in examples + check
        ),
        "unexpected libtool or test rules",
    )
    return {"library": library, "noinst_PROGRAMS": examples, "check_PROGRAMS": check}


def generated(files):
    """Apply only these version substitutions and the ebuild's libdir edit."""
    header = files["src/nxml.h.in"]
    for token, value in (
        (b"@VERSION@", b"0.18.6"),
        (b"@LIBNXML_MAJOR_VERSION@", b"0"),
        (b"@LIBNXML_MINOR_VERSION@", b"18"),
        (b"@LIBNXML_MICRO_VERSION@", b"6"),
    ):
        require(header.count(token) == 1, "unexpected nxml.h.in")
        header = header.replace(token, value)
    pc = (
        files["nxml.pc.in"]
        .replace(b"@prefix@", b"/usr")
        .replace(b"@includedir@", b"${prefix}/include")
        .replace(b"@VERSION@", b"0.18.6")
        .replace(b"${exec_prefix}/lib\n", b"${exec_prefix}/lib64\n")
    )
    return {"/usr/include/nxml.h": header, "/usr/lib64/pkgconfig/nxml.pc": pc}


def notices(cache, out, target, data):
    def save(name, block):
        dest = out / "W36Nxml" / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        with dest.open("xb") as stream:
            stream.write(block)
        return {"path": dest.relative_to(out).as_posix(), "sha256": sha(block)}

    # Preserve the credits and the conflicting statement outside extract05's
    # code scan. Its original full-member hash still covers the entire tar.
    whole = target["whole"] + ["ChangeLog", "README", "doc/main.doxy"]
    upstream, members = extract05.collect(data, dict(target, whole=whole), save)
    generic = (cache / "src/gentoo/licenses/LGPL-2.1").read_bytes()
    require(generic == (cache / "pilot/notices/LGPL-2.1.txt").read_bytes(), "pilot LGPL text")
    codes = [m for name, m in members.items() if name.endswith((".c", ".h", ".h.in"))]
    require(len(codes) == 20 and all(len(m["ranges"]) == 1 for m in codes), "notice coverage")
    owner = {
        "license": LICENSE,
        "restrict": "",
        "redistributable": False,
        "upstream": upstream,
        "texts": {"LGPL-2.1": save("gentoo/LGPL-2.1", generic)},
        "exceptions": [
            (
                "Headers say LGPL 2.1 or later and COPYING is v2.1. doc/main.doxy says LGPL 2.0. "
                "Resolve the discrepancy and license choice independently. No linking exception assumed."
            ),
            (
                "Check generated code, dependencies including curl, complete corresponding sources, "
                "relinking, privacy and actual installed ownership before reuse."
            ),
            (
                "This is a release dependency GPKG, outside the pilot recipes. Its saved RESTRICT "
                "is empty. Check any missing private installed field independently."
            ),
        ],
    }
    # Comparison material only. Do not add an inferred alternative to LICENSE.
    comparison = save("comparison/LGPL-2", (cache / "src/gentoo/licenses/LGPL-2").read_bytes())
    return {"owners": {CPV: owner}, "packages": {}, "review_required": True}, members, comparison
