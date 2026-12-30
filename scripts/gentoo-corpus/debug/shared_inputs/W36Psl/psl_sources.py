"""Source and attribution checks for the one pinned libpsl build."""

import hashlib
import re
import shutil

import base_evidence
import review_metadata
from base_evidence import members, require, sha, verify
from review_notices import decode, unique
from shared_inputs.Flex import recover_flex as flex
from validate import PINS

PF = "libpsl-0.23.3"
CP = "net-libs/libpsl"
CPV = "net-libs/" + PF
DIST = PF + ".tar.gz"
EBUILD = PF + ".ebuild"
UPSTREAM = "https://github.com/rockdaboot/libpsl/releases/download/0.23.3/"
DIST_SHA = "93941f85a1e7bd593fa94f299233cb5dfc91cd144fd9a78a6ceb75001c5b03be"
MIRROR = "https://distfiles.gentoo.org/distfiles/cc/"
TREE_URL = "https://codeload.github.com/gentoo/gentoo/tar.gz/"
GIT_API = "https://api.github.com/repos/rockdaboot/libpsl/git/"
TAG = "26444a64593519a815a2bd94ae5486f8cebd084e"
TAG_SHA = "8beb439a659343ad6d801fe5b2ed945090f24c48804018b3fa63a65ba8c82d3f"
COMMIT = "c486db8d221cbac55f87508d4da4db4497760997"
TREE_SHA = "66b7ff99b856f1cf22f7de0378b2f04bbf3637839aa98d1ec705c4d73e22d831"
LIST_COMMIT = "e1b8015c3b2f0f4f8c18659c2480fc1a22c07b20"
LIST_URL = f"https://raw.githubusercontent.com/publicsuffix/list/{LIST_COMMIT}/"
LIST = "public_suffix_list.dat"
MUSL = "musl-1.2.6"
MUSL_URL = "https://musl.libc.org/releases/"
MUSL_SHA = "d585fd3b613c66151fc3249e8ed44f77020cb5e6c1e635a616d3f9f82460512a"
DOCS = ("AUTHORS", "ChangeLog", "NEWS", "README.md")

# Original bytes, inclusive line numbers. review_notices shows only basenames.
NOTICES = {
    "LICENSE": ("LICENSE", None),
    "COPYING": ("COPYING", None),
    "AUTHORS": ("AUTHORS", None),
    "README.md": ("README.md", None),
    "LICENSE.chromium": ("src/LICENSE.chromium", None),
    "lookup_string_in_fixed_set.c.txt": ("src/lookup_string_in_fixed_set.c", (1, 6)),
    "psl-make-dafsa.txt": ("src/psl-make-dafsa", (1, 4)),
    "public_suffix_list.dat.txt": ("list/" + LIST, (1, 8)),
    "libpsl.h.txt": ("include/libpsl.h", (1, 26)),
    "src-psl.c.txt": ("src/psl.c", (1, 10)),
    "src-psl.c-punycode.txt": ("src/psl.c", (340, 376)),
    "src-psl.c-ipv4.txt": ("src/psl.c", (1616, 1621)),
    "src-psl.c-ipv6.txt": ("src/psl.c", (1661, 1665)),
    "tools-psl.c.txt": ("tools/psl.c", (1, 10)),
    "tools-psl.c-version.txt": ("tools/psl.c", (145, 146)),
    "psl.1.txt": ("tools/psl.1", (63, 69)),
    "psl-make-dafsa.1.txt": ("src/psl-make-dafsa.1", (35, 38)),
}
MEMBERS = {
    *DOCS,
    "version.txt",
    "libtool_version_info.txt",
    "meson.build",
    "meson_options.txt",
    "src/meson.build",
    "tools/meson.build",
    "include/meson.build",
    "src/suffixes_dafsa.h",
    "include/libpsl.h.in",
    "tools/psl.1.in",
    *(name for name, _ in NOTICES.values()),
}


def manifest_entry(manifest, kind, name, data):
    matches = [s.split() for s in manifest.decode().splitlines() if s.startswith(f"{kind} {name} ")]
    # GPKG DATA and tree DIST lines use opposite digest orders.
    (fields,) = matches
    hashes = dict(zip(fields[3::2], fields[4::2], strict=True))
    require(
        len(fields) == 7
        and int(fields[2]) == len(data)
        and hashes
        == {
            "BLAKE2B": hashlib.blake2b(data).hexdigest(),
            "SHA512": hashlib.sha512(data).hexdigest(),
        },
        f"Manifest mismatch: {kind} {name}",
    )

    return hashes


def tag_members(release, original):
    """Cross-check tracked files and the list gitlink. The distfile remains authoritative."""
    tag_path = "tags/" + TAG
    tree_path = "trees/" + COMMIT + "?recursive=1"
    tag = decode(release.file(GIT_API, tag_path, TAG_SHA).read_bytes())
    tree = decode(release.file(GIT_API, tree_path, TREE_SHA).read_bytes())
    require(
        tag["tag"] == "0.23.3"
        and tag["sha"] == TAG
        and tag["object"]["type"] == "commit"
        and tag["object"]["sha"] == tree["sha"] == COMMIT
        and tree["truncated"] is False,
        "unexpected libpsl tag or tree",
    )
    entries = unique((e["path"], e) for e in tree["tree"])
    link = entries["list"]
    require(
        link["type"] == "commit" and link["mode"] == "160000" and link["sha"] == LIST_COMMIT,
        "wrong list submodule",
    )

    def check(name, data, mode="100644"):
        entry = entries[name]
        # Compare the Git blob identifier. The two downloaded inputs have SHA-256 pins.
        git_blob = b"blob %d\0" % len(data) + data
        require(
            entry["type"] == "blob"
            and entry["mode"] == mode
            and entry["size"] == len(data)
            and entry["sha"] == hashlib.sha1(git_blob, usedforsecurity=False).hexdigest(),
            f"tagged source differs: {name}",
        )

    check(
        ".gitmodules",
        b'[submodule "list"]\n\tpath = list\n\turl = https://github.com/publicsuffix/list\n',
    )
    check("COPYING", b"LICENSE", "120000")  # the distribution contains a regular copy
    excluded = {
        "COPYING",
        "ChangeLog",
        "include/libpsl.h",
        "tools/psl.1",
        "src/suffixes_dafsa.h",
        "list/" + LIST,
    }
    compared = sorted(original.keys() - excluded)
    for name in compared:
        check(name, original[name], "100755" if name == "src/psl-make-dafsa" else "100644")
    return dict(
        tag=GIT_API + tag_path,
        tag_sha256=TAG_SHA,
        commit=COMMIT,
        tree=GIT_API + tree_path,
        tree_sha256=TREE_SHA,
        list_commit=LIST_COMMIT,
        matched_members=compared,
    )


def suffix_data(files):
    """Read literal generated data. Never run the generator or load a library."""
    header = files["src/suffixes_dafsa.h"]
    ((size, body),) = re.findall(rb"kDafsa\[(\d+)\] = \{([^}]*)\};", header)
    require(re.fullmatch(rb"(\s*0x[0-9a-f]{2},)+\s*", body), "nonliteral DAFSA")
    table = bytes(int(token, 16) for token in body.split(b",")[:-1])
    source = files["list/" + LIST]
    # libpsl's own identifier is SHA-1. SHA-256 identifies the archive and member.
    identifier = hashlib.sha1(source, usedforsecurity=False).hexdigest()
    require(
        len(table) == int(size) == 56267
        and b'_psl_sha1_checksum[] = "' + identifier.encode() + b'";' in header,
        "generated suffix table or list identifier",
    )
    return table, identifier


def archive(release, distfiles, tree_manifest):
    dist = release.file(UPSTREAM, DIST, DIST_SHA)
    mirror = release.cache / DIST
    if not mirror.exists() and not release.offline:
        data = flex.fetch(MIRROR + DIST)
        require(sha(data) == DIST_SHA, "Gentoo mirror mismatch")
        mirror.write_bytes(data)
    verify(mirror, DIST_SHA)
    require(mirror.read_bytes() == dist.read_bytes(), "upstream and Gentoo mirror differ")
    manifest_entry(tree_manifest, "DIST", DIST, dist.read_bytes())
    distfiles.mkdir()
    shutil.copyfile(dist, distfiles / DIST)
    (row,) = review_metadata.from_manifest(
        CPV, {"A": DIST}, tree_manifest, {}, base_evidence.URL, distfiles
    )
    require(row["url"] == MIRROR + DIST and row["sha256"] == DIST_SHA, "distfile record")
    return row, dist


def sources(release, out, repo, inherited):
    # No libpsl row in the sources dataset. Use the pilot-pinned Gentoo tree.
    for name in ("sources", "configurations", "variants"):
        require(
            not release.rows(
                flex.SOURCE, name, "SELECT cpv FROM read_parquet(?) WHERE cpv=?", [CPV]
            ),
            f"unexpected source index entry: {name}",
        )
    hashes = release.hashes[flex.SOURCE]
    require(
        not any(n.startswith(f"gentoo/{CP}/") or n.endswith("/" + DIST) for n in hashes),
        "unexpected libpsl release files",
    )
    tree = release.file(TREE_URL, PINS["tree"], PINS["tree_archive_sha256"])
    packages = {CPV: {"cp": CP}, "sys-libs/" + MUSL: {"cp": "sys-libs/musl"}}
    files = review_metadata.tree_files(tree, PINS, packages, packages, {})
    tree_manifest = files[CP + "/Manifest"][1]
    row, dist = archive(release, out / "distfiles", tree_manifest)
    full = repo[CP + "/Manifest"]
    manifest_hashes = manifest_entry(full, "DIST", DIST, dist.read_bytes())
    for kind, name in (("EBUILD", EBUILD), ("MISC", "metadata.xml")):
        data = repo[CP + "/" + name]
        require(sha(data) == files[CP + "/" + name][0], f"tree mismatch: {name}")
        manifest_entry(full, kind, name, data)
    require(not any(n.startswith(CP + "/files/") for n in files), "unexpected local files")
    eclasses = {}
    for ec in inherited.split():
        key = f"eclass/{ec}.eclass"
        digest = sha(repo[key])
        require(digest == files[key][0] == hashes["gentoo/" + key], key)
        eclasses[key] = digest

    raw = members(dist, {PF + "/" + name for name in MEMBERS})
    original = {name: raw[PF + "/" + name] for name in sorted(MEMBERS)}
    require(
        original["version.txt"].strip() == b"0.23.3"
        and original["libtool_version_info.txt"].strip() == b"8:8:3"
        and original["COPYING"] == original["LICENSE"]
        and b"src/LICENSE.chromium" in original["README.md"]
        and b"-Druntime=libidn2" in repo[CP + "/" + EBUILD]
        and b"-Dbuiltin=true" in repo[CP + "/" + EBUILD]
        and b"'list', 'public_suffix_list.dat'" in original["meson.build"]
        and b"config.set('WITH_LIBIDN2', enable_runtime == 'libidn2')" in original["meson.build"]
        and b"'lookup_string_in_fixed_set.c'," in original["src/meson.build"]
        and b"'psl.c'," in original["src/meson.build"]
        and b"'--output-format=cxx+'" in original["src/meson.build"]
        and b"install: true" in original["src/meson.build"]
        and b"install_data('psl-make-dafsa'" in original["src/meson.build"]
        and b"executable('psl', 'psl.c'" in original["tools/meson.build"]
        and b"install : true" in original["tools/meson.build"],
        "unexpected version, notices or Meson rules",
    )
    listed = original["list/" + LIST]
    require(release.file(LIST_URL, LIST, sha(listed)).read_bytes() == listed, "list mismatch")
    # Reference for the attribution inside src/psl.c, never a libpsl distfile.
    extra = release.file(MUSL_URL, MUSL + ".tar.gz", MUSL_SHA)
    manifest_entry(files["sys-libs/musl/Manifest"][1], "DIST", MUSL + ".tar.gz", extra.read_bytes())
    credit = MUSL + "/COPYRIGHT"
    copyright_text = members(extra, {credit})[credit]
    record = dict(
        archive=row,
        upstream=UPSTREAM + DIST,
        source_index_rows=0,
        manifest_hashes=manifest_hashes,
        git=tag_members(release, original),
        tree_files={k: v[0] for k, v in files.items() if k.startswith(CP + "/")},
        base_repository_manifest_sha256=sha(full),
        eclasses=eclasses,
        archive_members={PF + "/" + k: sha(v) for k, v in original.items()},
        list_url=LIST_URL + LIST,
        musl_reference=dict(url=MUSL_URL + MUSL + ".tar.gz", sha256=MUSL_SHA, member=credit),
    )
    return record, original, copyright_text


def notices(release, out, original, credit, old_notice):
    def save(name, data):
        path = "W36Psl/" + name
        dest = out / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        require(data.strip() and b"\0" not in data, f"invalid text {name}")
        dest.write_bytes(data)
        return {"path": path, "sha256": sha(data)}

    items = []
    for name, (member, span) in NOTICES.items():
        data = original[member]
        text = data
        if span:
            start, end = span
            lines = data.splitlines(keepends=True)
            require(1 <= start <= end <= len(lines), f"excerpt outside {member}")
            text = b"".join(lines[start - 1 : end])
        if member in {"AUTHORS", "COPYING", "LICENSE", "src/LICENSE.chromium"}:
            require(text.strip() in old_notice, f"earlier notice mismatch: {member}")
        items.append(
            dict(
                save(name, text),
                archive=DIST,
                member=PF + "/" + member,
                member_sha256=sha(data),
                lines=span,
            )
        )
    items.append(
        dict(
            save(MUSL + "-COPYRIGHT.txt", credit),
            archive=MUSL + ".tar.gz",
            member=MUSL + "/COPYRIGHT",
            member_sha256=sha(credit),
            reference_only=True,
        )
    )
    texts = {}
    for term in ("MIT", "MPL-2.0"):
        key = "gentoo/licenses/" + term
        data = release.file(flex.SOURCE, key).read_bytes()
        texts[term] = dict(save(key, data), url=flex.SOURCE + key)
    return dict(
        license="MIT",
        restrict="test",
        upstream=items,
        texts=texts,
        redistributable=False,
        exceptions=[
            "Keep the contributor and header grants alongside Gentoo's MIT template.",
            "Review Chromium binary attribution, disclaimer and non-endorsement for the "
            "linked lookup code and the generator. Preserve both file-specific credits.",
            "The built-in suffix data matches the archive table. Review MPL-2.0 notice, "
            "source availability and delivery for the list and generated representation.",
            "Check Vixie's IPv4 credit and musl inet_pton attribution. The musl 1.2.6 "
            "COPYRIGHT is a reference only. libpsl does not specify a musl revision.",
            "Costello's Punycode terms are conditional on building without IDNA support. "
            "Both verified libraries need libidn2. Check code selection independently.",
        ],
    )
