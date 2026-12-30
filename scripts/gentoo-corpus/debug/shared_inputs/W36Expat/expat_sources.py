"""Check Expat's source and recipe. Keep the documentation terms separate."""

import bz2
import hashlib
import tarfile
from pathlib import Path

import review_metadata
from base_evidence import require, sha
from review_notices import decode, unique
from shared_inputs.Flex.recover_flex import ROOT, SOURCE, TREE

CP = "dev-libs/expat"
PF = "expat-2.11.0"
CPV = "dev-libs/" + PF
ARCHIVE = PF + ".tar.xz"
EBUILD = PF + ".ebuild"
UPSTREAM = "https://github.com/libexpat/libexpat/releases/download/R_2_11_0/" + ARCHIVE
MIRROR = "https://distfiles.gentoo.org/distfiles/ff/" + ARCHIVE
TREE_URL = "https://codeload.github.com/gentoo/gentoo/tar.gz/" + TREE
SIBLING = ROOT + "gentoo-debug/recovery-20261229-b/w022/part-02/"
SIBLING_SUM = "76372196366e4d6ed3de7c3fd24a1d223a7ad424accf6d075507986260e2596f"
RECIPE = CPV + "@dadeecee85d083cc"


def manifest_entry(manifest, kind, name, data):
    [line] = [s.split() for s in manifest.decode().splitlines() if s.split()[:2] == [kind, name]]
    hashes = unique(zip(line[3::2], line[4::2], strict=True))
    require(
        int(line[2]) == len(data)
        and hashes
        == {
            "BLAKE2B": hashlib.blake2b(data).hexdigest(),
            "SHA512": hashlib.sha512(data).hexdigest(),
        },
        f"Manifest mismatch for {kind} {name}",
    )


def source_recipe(release, tree, pins, archive, upstream, installed, read):
    """Cross-check the Git archive, expanded Portage tree and sibling debug recipe."""
    for index in ("sources", "configurations", "variants"):
        require(
            not release.rows(SOURCE, index, "SELECT cpv FROM read_parquet(?) WHERE cpv=?", [CPV]),
            f"unexpected {index} row",
        )
    sums = release.hashes[SOURCE]
    require(
        not any(k.startswith(f"gentoo/{CP}/") or Path(k).name == ARCHIVE for k in sums),
        "unexpected source release file",
    )
    other = decode(release.file(SIBLING, "recipes.json").read_bytes())[RECIPE]
    require(other["cpv"] == CPV and other["base"] == pins["base_tar_sha256"], "sibling build")
    require(all(installed[k] == v for k, v in other["settings"].items()), "sibling settings")

    files = review_metadata.tree_files(tree, pins, {CPV: {"cp": CP}}, [CPV], {})
    manifest = files[CP + "/Manifest"][1]
    require(not any(k.startswith(CP + "/files/") for k in files), "unexpected local files")
    require(all(files[k][0] == v for k, v in other["files"].items()), "sibling tree files")
    prefix = "/var/db/repos/gentoo/"
    expanded = read(prefix + CP + "/Manifest")
    require(
        manifest == b"".join(s for s in expanded.splitlines(True) if s.startswith(b"DIST ")),
        "expanded Manifest differs from Git DIST rows",
    )
    ebuild = read(prefix + CP + "/" + EBUILD)
    for kind, name in (("EBUILD", EBUILD), ("MISC", "metadata.xml")):
        data = read(prefix + CP + "/" + name)
        manifest_entry(expanded, kind, name, data)
        require(sha(data) == files[CP + "/" + name][0], f"Git mismatch for {name}")
    require(sha(ebuild) == other["installed_ebuild_sha256"], "installed recipe")
    md = read(prefix + "metadata/md5-cache/" + CPV)
    fields = unique(line.split("=", 1) for line in md.decode().splitlines())
    require(
        fields["_md5_"] == md5(ebuild)
        and fields["SRC_URI"] == UPSTREAM
        and fields["RESTRICT"] == "!test? ( test )"
        and "test" not in installed["USE"].split()
        and installed["RESTRICT"] == "test"
        and installed["LICENSE"] == "MIT"
        and "unicode" in installed["USE"].split(),
        "metadata cache mismatch",
    )
    for key in ("EAPI", "IUSE", "LICENSE", "SLOT", "KEYWORDS"):
        require(fields[key] == installed[key], f"metadata cache {key}")
    tokens = fields["_eclasses_"].split()
    classes = unique(zip(tokens[::2], tokens[1::2], strict=True))
    require(classes.keys() == set(installed["INHERITED"].split()), "inherited eclasses")
    checked = {}
    for name, digest in classes.items():
        path = "eclass/" + name + ".eclass"
        data = read(prefix + path)
        require(
            md5(data) == digest and sha(data) == files[path][0] == sums["gentoo/" + path],
            f"eclass mismatch for {name}",
        )
        checked[path] = sha(data)

    data = archive.read_bytes()
    require(data == upstream.read_bytes(), "upstream and mirror differ")
    manifest_entry(manifest, "DIST", ARCHIVE, data)
    [entry] = review_metadata.from_manifest(
        CPV, {"A": ARCHIVE}, manifest, {}, SOURCE, archive.parent
    )
    require(
        other["archives"] == [dict(entry, cpv=CPV, license="MIT")] and entry["url"] == MIRROR,
        "sibling archive mismatch",
    )
    return entry, {
        "archive": entry,
        "upstream": UPSTREAM,
        "tree_archive": TREE_URL,
        "tree_files": {
            k: v[0]
            for k, v in files.items()
            if k in (CP + "/" + EBUILD, CP + "/metadata.xml", CP + "/Manifest")
        }
        | checked,
        "expanded_manifest_sha256": sha(expanded),
        "metadata_cache_sha256": sha(md),
        "dist": next(
            s for s in manifest.decode().splitlines() if s.startswith("DIST " + ARCHIVE + " ")
        ),
        "source_index_rows": 0,
        "sibling_recipe": RECIPE,
    }


def md5(data):
    return hashlib.md5(data, usedforsecurity=False).hexdigest()


def members(archive):
    result = {}
    with tarfile.open(archive, "r:xz") as tar:
        for member in tar:
            if member.isdir():
                continue
            name = member.name.removeprefix(PF + "/")
            require(
                name != member.name
                and Path(name).as_posix() == name
                and not Path(name).is_absolute()
                and ".." not in Path(name).parts
                and member.isfile()
                and member.size <= 16 << 20
                and name not in result,
                f"invalid source member {member.name}",
            )
            result[name] = tar.extractfile(member).read()
    require(b"# Expat, Release 2.11.0" in result["README.md"], "unexpected README")
    return result


def match_installed(files, image):
    matched = {}
    for path, name in {
        "/usr/include/expat.h": "lib/expat.h",
        "/usr/include/expat_external.h": "lib/expat_external.h",
        "/usr/share/man/man1/xmlwf.1.bz2": "doc/xmlwf.1",
        f"/usr/share/doc/{PF}/AUTHORS.bz2": "AUTHORS",
        f"/usr/share/doc/{PF}/README.md.bz2": "README.md",
        f"/usr/share/doc/{PF}/changelog.bz2": "Changes",
        **{
            f"/usr/share/doc/{PF}/html/{f}": "doc/" + f
            for f in ("ok.min.css", "style.css", "reference.html")
        },
    }.items():
        data = image[path]
        require(
            (bz2.decompress(data) if path.endswith(".bz2") else data) == files[name],
            f"installed source differs for {path}",
        )
        matched[path] = name
    require(
        image["/usr/include/expat_config.h"]
        == files["expat_config.h"].replace(b"#define HAVE_CXX11 1", b"/* #undef HAVE_CXX11 */"),
        "generated header",
    )
    return matched


def notices(release, files, out, units):
    def save(path, data):
        require(data.strip() and b"\0" not in data, f"invalid notice {path}")
        dest = out / "W36Expat" / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        with dest.open("xb") as f:
            f.write(data)
        return {"path": dest.relative_to(out).as_posix(), "sha256": sha(data)}

    def excerpt(name, data=None):
        original = files[name]
        item = save(name if data is None else name + ".notice", original if data is None else data)
        return dict(
            item,
            archive=ARCHIVE,
            member=PF + "/" + name,
            member_sha256=sha(original),
            byte_count=len(original if data is None else data),
        )

    def generic(token):
        name = "gentoo/licenses/" + token
        return dict(save(name, release.file(SOURCE, name).read_bytes()), url=SOURCE + name)

    for name in ("AUTHORS", "COPYING"):
        published = release.file(SIBLING, "notices/dev-libs__" + PF + "-" + name)
        require(files[name] == published.read_bytes(), f"sibling {name} mismatch")
    upstream = [excerpt(name) for name in ("COPYING", "AUTHORS", "README.md")]
    local = {name for unit in units.values() for name in unit["line_members"]}
    internal = []
    for name, data in sorted(files.items()):
        library = name.startswith(("lib/", "xmlwf/")) and name.endswith((".c", ".h"))
        if not library and name not in local:
            continue
        # Include the non-MIT block even though it contains no "Copyright".
        header = data[: data.index(b"*/") + 2]
        marker = b"SPDX-License-Identifier: CC0-1.0" if name == "lib/siphash.h" else b"MIT license"
        require(header.startswith(b"/*") and marker in header, f"incomplete notice {name}")
        (upstream if library else internal).append(excerpt(name, header))
    require(b'#include "siphash.h"' in files["lib/xmlparse.c"], "missing SipHash include")
    texts = {key: generic(key) for key in ("MIT", "CC0-1.0")}
    require(texts["MIT"]["sha256"] == release.hashes[SIBLING]["notices/MIT.txt"], "MIT mismatch")
    owner = {
        "license": "MIT",
        "restrict": "test",
        "redistributable": False,
        "upstream": upstream,
        "texts": texts,
        "exceptions": [
            "Keep upstream COPYING and individual credits. Gentoo MIT includes optional X11 language.",
            "xmlparse.c includes siphash.h with its own CC0-1.0 dedication and modification history.",
            "Header selection includes optional and xmlwf sources. Verify applicability, generated "
            "files, other components, attribution completeness and private build history separately.",
            "The xmlwf manual specifies GNU FDL 1.1. Check separate documentation and CSS terms "
            "if including documentation.",
        ],
    }
    docs = {
        "texts": {"FDL-1.1": generic("FDL-1.1")},
        "upstream": [
            excerpt("doc/xmlwf.xml"),
            excerpt("doc/xmlwf.1"),
            excerpt("doc/ok.min.css"),
            excerpt("doc/style.css"),
            excerpt("doc/reference.html"),
        ],
    }
    return owner, docs, internal
