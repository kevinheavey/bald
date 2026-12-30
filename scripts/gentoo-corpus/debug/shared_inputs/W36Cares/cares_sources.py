"""Recover the exact unindexed c-ares distfile, Gentoo recipe and source notices."""

import bz2
import re
import subprocess
import tarfile
import tempfile
from pathlib import Path

import base_evidence
from base_evidence import require, sha, verify
from pilot.part2.extract import check_manifest
from review_metadata import from_manifest
from review_owners import unique
from validate import PINS

from cares_installed import ARCHIVE, CP, CPV, EBUILD, PF, REPO, VDB, md5, regular

UPSTREAM = "https://github.com/c-ares/c-ares/releases/download/v1.34.9/" + ARCHIVE
ARCHIVE_SHA = "9364b70a12eb59a06830fb488d9357f90100dff0d98b23ea3593a183d43e6f2f"
KEY_CP = "sec-keys/openpgp-keys-bradhouse"
KEY = "openpgp-keys-bradh352-github-20260703.asc"
KEY_EBUILD = "openpgp-keys-bradhouse-20260703.ebuild"
PRIMARY = "DA7D64E4C82C6294CB73A20E22E3D13B5411B7CA"
SIGNER = "75EB6CA0E63E90C4FF2C868FC1D15611B2E4720B"
TEXTS = ("MIT", "ISC", "BSD", "APSL-2")
DOCUMENTS = ("AUTHORS", "README.md", "RELEASE-NOTES.md")


def signature(distfiles):
    """Use only the Manifest-checked public key. Never consult a personal keyring."""
    with tempfile.TemporaryDirectory() as home:
        ring = Path(home) / "public.gpg"
        gpg = ["gpg", "--no-options", "--homedir", home, "--batch", "--no-auto-key-retrieve"]
        subprocess.run([*gpg, "--dearmor", "--output", ring, distfiles / KEY], check=True)
        proc = subprocess.run(
            [
                *gpg,
                "--no-default-keyring",
                "--keyring",
                ring,
                "--status-fd=1",
                "--verify",
                distfiles / (ARCHIVE + ".asc"),
                distfiles / ARCHIVE,
            ],
            capture_output=True,
        )
    signatures = [
        line.split()
        for line in proc.stdout.decode().splitlines()
        if line.startswith("[GNUPG:] VALIDSIG ")
    ]
    require(
        proc.returncode == 0
        and len(signatures) == 1
        and signatures[0][2] == SIGNER
        and signatures[0][-1] == PRIMARY,
        "bad detached release signature",
    )
    return {
        "signing_subkey": SIGNER,
        "primary": PRIMARY,
        "key_file": KEY,
        "key_sha256": sha((distfiles / KEY).read_bytes()),
        "signature_sha256": sha((distfiles / (ARCHIVE + ".asc")).read_bytes()),
    }


def gentoo(root, base, source_sums, installed, metadata):
    """The Git Manifests are thin. Check their DIST lines against the expanded tree."""
    tree = {}

    def embedded(name):
        data = regular(base.archive, base.members[REPO + name])
        tree[name] = sha(data)
        return data

    require(
        embedded("metadata/timestamp.commit").decode().split()[0] == PINS["tree"],
        "embedded tree commit",
    )
    for package, recipe in [(CP, EBUILD), (KEY_CP, KEY_EBUILD)]:
        directory = root / "tree" / package
        raw = embedded(package + "/Manifest")
        dist = b"".join(line for line in raw.splitlines(True) if line.startswith(b"DIST "))
        require(dist == (directory / "Manifest").read_bytes(), f"Git Manifest {package}")
        data = embedded(f"{package}/{recipe}")
        check_manifest(raw.decode(), "EBUILD", recipe, data)
        if package == CP:
            require(data == metadata[EBUILD] == (directory / recipe).read_bytes(), "tree ebuild")
            xml = embedded(CP + "/metadata.xml")
            check_manifest(raw.decode(), "MISC", "metadata.xml", xml)
            require(xml == (directory / "metadata.xml").read_bytes(), "package metadata.xml")
            require(b"AUX " not in raw and b"elibtoolize" in data, "unexpected package patches")
        else:
            require((PRIMARY + ":bradh352:github,ubuntu,openpgp").encode() in data, "key ebuild")
    cache = unique(
        line.split("=", 1) for line in embedded("metadata/md5-cache/" + CPV).decode().splitlines()
    )
    flags = installed["flags"]
    require(
        cache["_md5_"] == md5(metadata[EBUILD])
        and cache["RESTRICT"] == "!test? ( test )"
        and cache["SRC_URI"] == f"{UPSTREAM} verify-sig? ( {UPSTREAM}.asc )"
        and all(cache[k] == flags[k] for k in ("EAPI", "SLOT", "LICENSE", "KEYWORDS", "IUSE")),
        "Gentoo metadata cache",
    )
    ec = cache["_eclasses_"].split()
    eclasses = unique(zip(ec[::2], ec[1::2], strict=True))
    require(eclasses.keys() == set(flags["INHERITED"].split()), "inherited eclasses")
    for name in [f"eclass/{e}.eclass" for e in eclasses] + [f"licenses/{t}" for t in TEXTS]:
        data = embedded(name)
        if name.startswith("eclass/"):
            require(md5(data) == eclasses[Path(name).stem], f"cache digest {name}")
        require(sha(data) == source_sums["gentoo/" + name], f"tree digest {name}")
        verify(root / "src/gentoo" / name, sha(data))
    return tree


def distfile(root, published, metadata, installed):
    dist = root / "distfiles"
    manifest = (root / "tree" / CP / "Manifest").read_bytes()
    for name in (ARCHIVE, ARCHIVE + ".asc"):
        data = (dist / name).read_bytes()
        check_manifest(manifest.decode(), "DIST", name, data)
        require(data == (root / "upstream" / name).read_bytes(), f"upstream mismatch {name}")
    key_manifest = (root / "tree" / KEY_CP / "Manifest").read_text()
    check_manifest(key_manifest, "DIST", KEY, (dist / KEY).read_bytes())
    signing = signature(dist)
    archives = from_manifest(CPV, {"A": ARCHIVE}, manifest, {}, "", dist)
    require(
        archives[0]["sha256"] == ARCHIVE_SHA
        and published == dict(archives[0], cpv=CPV, license="MIT ISC"),
        "debug source row",
    )
    # Match the installed recipe layout, including the compressed environment hash.
    fields = ["BINPKGMD5", "CFLAGS", "CXXFLAGS", "INHERITED", "LICENSE", "USE"]
    expected = {
        "cpv": CPV,
        "location": VDB,
        "archives": archives,
        "flags": {k: installed["flags"][k] for k in fields},
        "build_environment_sha256": installed["build_environment_sha256"],
        "ebuild_sha256": installed["ebuild_sha256"],
    }
    selected = {f"{VDB}/{k}": metadata[k] for k in [*fields, "RESTRICT", EBUILD, "environment.bz2"]}
    recipe, restriction = base_evidence.recipe(CPV, selected, expected, {})
    recipe["flags"]["RESTRICT"] = restriction
    with tarfile.open(dist / ARCHIVE, "r:gz") as archive:
        files = unique(
            (m.name.removeprefix(PF + "/"), regular(archive, m))
            for m in archive
            if m.isfile() and m.name.startswith(PF + "/")
        )
    require(
        len(files) == 532
        and b'CARES_VERSION_INFO="21:8:19"' in files["configure.ac"]
        and b"AC_INIT([c-ares], [1.34.9]" in files["configure.ac"],
        "archive identity",
    )
    require(
        b"#ifdef __APPLE__" in files["src/lib/ares_sysconfig_mac.c"]
        and not any(Path(name).name == "bitncmp.c" for name in files),
        "conditional sources",
    )
    for name in ("LICENSE.md", "AUTHORS"):
        require(
            files[name] == (root / "observed/notices" / f"{ARCHIVE}-{name}.txt").read_bytes(),
            f"public notice differs {name}",
        )
    return files, recipe, signing


def installed_sources(image, files):
    matched, generated = {}, {}
    for path, value in sorted(image.items()):
        if path.startswith("/usr/include/"):
            if path.endswith("/ares_build.h"):
                generated[path] = sha(value)
                continue
            name = path.removeprefix("/usr/")
        elif path.startswith("/usr/share/man/"):
            name = "docs/" + Path(path).name.removesuffix(".bz2")
        elif path.startswith(f"/usr/share/doc/{PF}/"):
            name = Path(path).name.removesuffix(".bz2")
            require(name in DOCUMENTS, f"unknown document {path}")
        else:
            continue
        data = bz2.decompress(value) if path.endswith(".bz2") else value
        require(data == files[name], f"installed source differs {name}")
        matched[path] = {"member": name, "sha256": sha(data)}
    pc = "/usr/lib64/pkgconfig/libcares.pc"
    require(
        len(matched) == 159
        and len(generated) == 2
        and b"include <x86_64-pc-linux-gnu/ares_build.h>" in image["/usr/include/ares_build.h"]
        and b"Generated from ares_build.h.in"
        in image["/usr/include/x86_64-pc-linux-gnu/ares_build.h"]
        and b"Version: 1.34.9\n" in image[pc]
        and b" -lcares\n" in image[pc],
        "installed headers, docs or pkg-config",
    )
    generated[pc] = sha(image[pc])
    return {"matched": matched, "generated": generated}


NOTES = [
    "The literal Gentoo LICENSE is MIT ISC. Retain upstream LICENSE.md and AUTHORS. "
    "Check differing years, contributors, the ARES_COPYRIGHT macro and template placeholders.",
    "Both inet_ntop.c and inet_net_pton.c pair MIT SPDX identifiers with ISC-style "
    "grants. Review the ISC notices, Chehade and Vixie credits. No bitncmp.c in this release.",
    "ares_sortaddrinfo.c carries BSD-3-Clause terms for WIDE, Android and Selivanov. "
    "Preserve the binary attribution, disclaimer and non-endorsement terms.",
    "Check the public-domain snippet references in util/ares_math.c. Apple's dnsinfo.h "
    "refers to APSL 2.0. The macOS source is conditional and no defined functions were "
    "found in its release object. Check applicability separately.",
    "Review optional code, generated headers, build tools, documentation, omitted terms "
    "and public contact details. No general linking exception or redistribution decision.",
    "The base has no recorded tree revision. The release target is a distinct build. "
    "Verify actual build inputs, historical eclasses and source correspondence separately.",
]


def excerpts(name, data):
    if name in ("LICENSE.md", *DOCUMENTS):
        yield 0, len(data)
    elif name.endswith((".c", ".h", ".h.in", ".h.cmake")):
        # In particular, keep both leading blocks in ares_sortaddrinfo.c and
        # the interior author comments in the two inet implementation files.
        for match in re.finditer(rb"/\*.*?\*/", data, re.S):
            if re.search(
                rb"copyright|licen[cs]e|author:|bithacks|opensource\.apple\.com", match[0], re.I
            ):
                end = match.end()
                if match[0] == b"/* This is the global package copyright */":
                    end = data.index(b"\n", end + 1)
                    require(b"#define ARES_COPYRIGHT" in data[match.start() : end], name)
                yield match.start(), end
    else:
        marker = b'.\\"' if name.endswith(".3") else b"dnl" if name == "configure.ac" else b"#"
        end = 0
        for line in data.splitlines(keepends=True):
            if not line.startswith(marker):
                break
            end += len(line)
        require(b"Copyright" in data[:end] and b"SPDX" in data[:end], f"missing notice {name}")
        yield 0, end


def notices(root, out, files):
    folder = out / "W36Cares"
    folder.mkdir()

    def save(name, data):
        require(data.strip() and b"\0" not in data and Path(name).name == name, "invalid notice")
        data.decode("utf-8")
        (folder / name).write_bytes(data)
        return {"path": "W36Cares/" + name, "sha256": sha(data)}

    texts = {n: save(n, (root / "src/gentoo/licenses" / n).read_bytes()) for n in TEXTS}
    sources = sorted(
        n
        for n in files
        if n.startswith(("include/", "src/lib/")) and n.endswith((".h", ".c", ".h.in", ".h.cmake"))
    )
    manuals = sorted(n for n in files if n.startswith("docs/") and n.endswith(".3"))
    builds = [
        "Makefile.am",
        "src/Makefile.am",
        "src/lib/Makefile.am",
        "src/lib/Makefile.inc",
        "include/Makefile.am",
        "docs/Makefile.am",
        "configure.ac",
        "libcares.pc.in",
    ]
    require(len(sources) == 137 and len(manuals) == 151, "source or manual coverage")
    blocks, origins = {}, {}
    for name in ["LICENSE.md", *DOCUMENTS, *sources, *builds, *manuals]:
        data = files[name]
        spans = []
        for number, (start, end) in enumerate(excerpts(name, data), 1):
            chunk = data[start:end]
            digest = sha(chunk)
            if digest not in blocks:
                label = name.replace("/", "__")
                if len(chunk) != len(data):
                    label += f".{number}.txt"
                blocks[digest] = save(label, chunk)
            spans.append(dict(blocks[digest], start=start, end=end))
        require(spans or name == "src/lib/ares_config.h.in", f"missing attribution {name}")
        origins[name] = {"member_sha256": sha(data), "excerpts": spans}
    return {
        "license": "MIT ISC",
        "restrict": "test",
        "redistributable": False,
        "upstream": list(blocks.values()),
        "texts": texts,
        "exceptions": NOTES,
    }, origins
