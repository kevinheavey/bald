"""Zlib 1.4 recipe, archive and notice checks for owner_zlib.py."""

import hashlib
import re
import subprocess
import tarfile
import tempfile
from pathlib import Path

import review_metadata
import validate
from base_evidence import URL, require, sha, verify
from shared_inputs.TerminalBase.terminal_base import ZLIB

CP = "sys-libs/zlib"
PF = "zlib-1.4"
ARCHIVE = PF + ".tar.xz"
PATCHES = (
    "zlib-1.4-minizip-drop-crypt-header.patch",
    "zlib-1.3.1-configure-fix-AR-RANLIB-NM-detection.patch",
    "zlib-1.3.1-configure-fix-AR-libtool-on-darwin.patch",
)
SIG = ARCHIVE + ".asc"
KEY = "openpgp-keys-madler-20220328.asc"
KEY_MANIFEST = "sec-keys/openpgp-keys-madler/Manifest"
FINGERPRINT = "5ED46A6721D365587791E2AA783FCD8E58BCAFBA"
CREDIT = "(C) 1995-2026 Jean-loup Gailly and Mark Adler"
DOCUMENTS = (
    "README",
    "FAQ",
    "ChangeLog",
    "doc/algorithm.txt",
    "doc/txtvsbin.txt",
    "doc/rfc1950.txt",
    "doc/rfc1951.txt",
    "doc/rfc1952.txt",
    "zlib.3",
)
TESTS = ("test/example.c", "test/minigzip.c")
GENERATED = {"crc32.h", "inffixed.h", "trees.h"}


def manifest_entry(manifest, path):
    data = path.read_bytes()
    [row] = [
        s.split()
        for s in manifest.decode().splitlines()
        if s.split()[:2] == ["DIST", path.name]
    ]
    hashes = validate.unique(zip(row[3::2], row[4::2], strict=True))
    require(
        len(data) == int(row[2])
        and hashlib.sha512(data).hexdigest() == hashes["SHA512"]
        and hashlib.blake2b(data).hexdigest() == hashes["BLAKE2B"],
        f"DIST mismatch {path.name}",
    )
    return {"file": path.name, "size": len(data), "sha256": sha(data), **hashes}


def signature(cache, tree, parent):
    """Verify only the pinned detached signature. Never read personal keyrings."""
    key, sig = cache / "verify" / KEY, cache / "verify" / SIG
    key_info = manifest_entry(tree[KEY_MANIFEST], key)
    sig_info = manifest_entry(tree[f"{CP}/Manifest"], sig)
    with tempfile.TemporaryDirectory(dir=parent) as home:
        ring = str(Path(home).resolve() / "public.gpg")
        gpg = [
            "gpg",
            "--no-options",
            "--homedir",
            home,
            "--batch",
            "--no-tty",
            "--no-autostart",
            "--no-auto-key-retrieve",
        ]
        subprocess.run([*gpg, "--output", ring, "--dearmor", key], check=True)
        result = subprocess.run(
            [
                *gpg,
                "--no-default-keyring",
                "--keyring",
                ring,
                "--status-fd",
                "1",
                "--verify",
                sig,
                cache / "dist" / ARCHIVE,
            ],
            capture_output=True,
            check=False,
        )
    if result.returncode:
        raise ValueError(
            f"signature verification failed: {result.stderr.decode(errors='replace')}"
        )
    [status] = [
        s.split()
        for s in result.stdout.decode().splitlines()
        if s.startswith("[GNUPG:] VALIDSIG ")
    ]
    require(
        status[2] == status[-1] == FINGERPRINT and status[8:10] == ["17", "2"],
        "unexpected signature or signer",
    )
    return {
        "key": key_info,
        "signature": sig_info,
        "fingerprint": FINGERPRINT,
        "algorithm": "DSA/SHA-1",
        "date": status[3],
    }


def check_dist(manifest, dist, recipe):
    # The installed A contains one archive. verify-sig is off. Do not select
    # another version, the detached signature or the whole package directory.
    entries = review_metadata.from_manifest(
        ZLIB, {"A": ARCHIVE}, manifest, {}, URL, dist
    )
    require(entries == recipe["archives"], "Manifest vs installed archive")
    return {**entries[0], **manifest_entry(manifest, dist / ARCHIVE)}


def source_tree(cache, recipe, sources):
    target = validate.index(
        validate.parse((cache / "target/recipes.json").read_bytes())
    )[ZLIB]
    require(
        target["source_revision"] == validate.PINS["tree"]
        and target["ebuild_sha256"] == recipe["ebuild_sha256"]
        and target["license"] == recipe["flags"]["LICENSE"] == "ZLIB"
        and target["use"] == recipe["flags"]["USE"],
        "debug recipe mismatch",
    )
    eclasses = target["eclasses"]
    require(
        set(eclasses)
        == {f"gentoo/eclass/{n}.eclass" for n in recipe["flags"]["INHERITED"].split()}
        and all(sources[k] == v for k, v in eclasses.items()),
        "source eclasses",
    )
    files = {
        f"{CP}/{PF}.ebuild": target["ebuild_sha256"],
        f"{CP}/Manifest": target["manifest_sha256"],
        f"{CP}/metadata.xml": "150335c35924b1f54fc9f97e2770608f7900e059a051244fc75ea85536556d98",
        "licenses/ZLIB": sources["gentoo/licenses/ZLIB"],
        KEY_MANIFEST: "857bdd53e0659117ca5ba03b29c0c06d56b85c65d56c3e1f2f186a23d4932d4c",
    }
    files.update({k.removeprefix("gentoo/"): v for k, v in eclasses.items()})
    files.update(
        {f["path"].removeprefix("gentoo/"): f["sha256"] for f in target["recipe_files"]}
    )
    tree = cache / "tree.tgz"
    verify(tree, validate.PINS["tree_archive_sha256"])
    found = {}
    with tarfile.open(tree, "r|gz") as archive:
        require(
            archive.pax_headers.get("comment") == target["source_revision"],
            "tree commit",
        )
        for entry in archive:
            name = entry.name.partition("/")[2]
            if name in files:
                require(
                    entry.isfile() and name not in found, f"invalid tree member {name}"
                )
                found[name] = archive.extractfile(entry).read()
    require(
        {name: sha(data) for name, data in found.items()} == files, "tree file hashes"
    )
    archive = check_dist(found[f"{CP}/Manifest"], cache / "dist", recipe)
    ebuild = found[f"{CP}/{PF}.ebuild"]
    require(
        b'emake install DESTDIR="${D}" LDCONFIG=:' in ebuild
        and b"if ! use static-libs" in ebuild
        and b"/libz.a || die" in ebuild,
        "ebuild install rules",
    )
    credits = {}
    for filename in PATCHES:
        text = found[f"{CP}/files/{filename}"].decode()
        credits[filename] = [
            s for s in text.splitlines() if s.startswith(("From:", "Suggested-by:"))
        ]
    return found, {
        "archive": archive,
        "tree_files": files,
        "patch_order": PATCHES,
        "patch_credits": credits,
        "ebuild_notice": ebuild.decode().splitlines()[:2],
    }


def source_members(archive):
    result = {}
    with tarfile.open(archive, "r:xz") as tar:
        for item in tar:
            name = item.name.removeprefix(PF + "/")
            if name not in (
                *DOCUMENTS,
                *TESTS,
                "LICENSE",
                "Makefile.in",
                "zlib.map",
                "zlib.pc.in",
                "configure",
                "contrib/minizip/Makefile.am",
                "zconf.h.in",
            ) and ("/" in name or not name.endswith((".c", ".h"))):
                continue
            require(
                item.name == PF + "/" + name
                and item.isfile()
                and name not in result
                and item.size <= 16 << 20,
                f"invalid source {name}",
            )
            result[name] = tar.extractfile(item).read()
    return result


def patch_check(parent, files, tree):
    # Apply only authenticated patches to the two named members in a fresh
    # private directory. Never run the ebuild, configure or any package code.
    names = ["configure", "contrib/minizip/Makefile.am"]
    with tempfile.TemporaryDirectory(dir=parent) as tmp:
        root = Path(tmp)
        for name in names:
            (root / name).parent.mkdir(parents=True, exist_ok=True)
            (root / name).write_bytes(files[name])
        for name in PATCHES:
            subprocess.run(
                [
                    "patch",
                    "-p1",
                    "--silent",
                    "--batch",
                    "--forward",
                    "--fuzz=0",
                    "--no-backup-if-mismatch",
                ],
                cwd=root,
                check=True,
                input=tree[f"{CP}/files/{name}"],
            )
        return {name: sha((root / name).read_bytes()) for name in names}


def pic_objects(makefile):
    require(
        b"SHAREDLIBV=libz.so.1.4\n" in makefile
        and b"cp $(SHAREDLIBV) $(DESTDIR)$(sharedlibdir);" in makefile
        and b"install: install-libs\n" in makefile,
        "upstream installation rules",
    )
    groups = re.findall(rb"^PIC_OBJ[ZG] = (.+)$", makefile, re.MULTILINE)
    names = b" ".join(groups).decode().split()
    require(len(groups) == 2 and len(names) == len(set(names)) == 15, "PIC objects")
    return names


def install_rules(tree, files):
    """Record literal references with line numbers. Do not evaluate make or shell commands."""
    rules = {
        f"{CP}/{PF}.ebuild": (
            b"--shared",
            b"emake install DESTDIR=",
            b"if ! use static-libs",
            b'rm "${ED}"/usr/$(get_libdir)/libz.a',
            b"dodoc FAQ README",
        ),
        "Makefile.in": (
            b"SHAREDLIBV=",
            b"SHAREDLIBM=",
            b"install: install-libs",
            b"install-libs:",
            b"cp $(SHAREDLIBV)",
            b"ln -s $(SHAREDLIBV)",
            b"teststatic:",
            b"testshared:",
            b"test64:",
        ),
        "zlib.h": (b"#define ZLIB_VERSION ", b"#define ZLIB_VERNUM "),
    }
    return {
        name: [
            {"line": i, "text": line.decode().strip()}
            for i, line in enumerate(
                (tree if name in tree else files)[name].splitlines(), 1
            )
            if line.lstrip().startswith(prefixes)
        ]
        for name, prefixes in rules.items()
    }


def attribution(files, out, owner):
    """Keep the full license. Credit comments are excerpts with member digests."""
    upstream = owner["upstream"]
    related = []
    require(
        files["LICENSE"] == (out / upstream[0]["path"]).read_bytes()
        and files["LICENSE"] in files["README"]
        and CREDIT.encode() in files["LICENSE"],
        "upstream attribution",
    )
    upstream[0]["archive_sha256"] = owner["archive_sha256"]
    owner["attribution"] = [CREDIT]

    def save(name, excerpt, suffix="", scope="library"):
        require(
            excerpt.strip() and excerpt in files[name], f"incomplete excerpt {name}"
        )
        path = f"upstream/{PF}/{name.removesuffix('.txt')}{suffix}.txt"
        (out / path).parent.mkdir(parents=True, exist_ok=True)
        (out / path).write_bytes(excerpt)
        entries = upstream if scope == "library" else related
        entries.append(
            {
                "path": path,
                "sha256": sha(excerpt),
                "member": f"{PF}/{name}",
                "member_sha256": sha(files[name]),
                "archive": ARCHIVE,
                "archive_sha256": owner["archive_sha256"],
                "scope": scope,
                "excerpt": files[name] != excerpt,
            }
        )

    save("README", files["README"])
    save("FAQ", files["FAQ"])
    save("Makefile.in", files["Makefile.in"].split(b"\n\n", 1)[0] + b"\n")
    man = files["zlib.3"]
    save("zlib.3", man[man.index(b".SH AUTHORS AND LICENSE") :])
    for name in DOCUMENTS:
        if name.startswith("doc/rfc"):
            data = files[name]
            notice = data[data.index(b"\nNotices\n") + 1 : data.index(b"\nAbstract\n")]
            require(
                b"Copyright (c) 1996 L. Peter Deutsch" in notice
                and b"marked." in notice,
                f"missing document notice {name}",
            )
            save(name, notice, "-notice", scope="installed documentation only")
    for name in sorted(files):
        if not name.endswith((".h", ".c", ".h.in")):
            continue
        data = files[name]
        end = data.index(b"*/") + 2
        require(data.startswith(b"/*"), f"not a header {name}")
        if name in GENERATED:
            require(b"automatic" in data[:end], f"unexpected generated header {name}")
        else:
            require(b"Copyright" in data[:end], f"missing credit {name}")
        # Include the algorithm acknowledgements and embedded copyright requests.
        if name in ("deflate.c", "inftrees.c"):
            end = data.index(b"*/", data.index(b"_copyright[]")) + 2
        save(
            name, data[:end], scope="test program only" if name in TESTS else "library"
        )

    # These acknowledgements are separate from the leading notices.
    for name, author in (
        ("adler32.c", b"John Reiser"),
        ("trees.c", b"Haruhiko Okumura"),
    ):
        [credit] = [
            s for s in re.findall(rb"/\*.*?\*/", files[name], re.DOTALL) if author in s
        ]
        save(name, credit, "-credit")

    owner["exceptions"] = [
        "Gentoo ZLIB has placeholders. Keep the actual upstream notices and review credits.",
        (
            "Review origin, marking of changes and notice retention. See README and FAQ 22-24 "
            "including the guidance on distributing the library with headers."
        ),
        "FAQ 42 distinguishes contrib licenses. No minizip or static archive is covered.",
        "Keep RFC 1950-1952 terms with their documents. Test credits apply to separate programs.",
        "Check generated code, Gentoo patches and completeness separately. No clearance.",
    ]
    owner["redistributable"] = False
    return related
