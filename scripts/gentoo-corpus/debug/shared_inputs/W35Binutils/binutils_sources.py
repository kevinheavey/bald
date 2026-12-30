"""Exact source selection, patch check and private attribution for binutils-libs."""

import hashlib
import io
import posixpath
import re
import subprocess
import tarfile
import tempfile
from pathlib import Path

import pyarrow.parquet as pq
from base_evidence import URL, require, sha, verify
from elftools.elf.elffile import ELFFile

PF = "binutils-libs-2.47"
CPV = "sys-libs/" + PF
PACKAGE = "gentoo/sys-libs/binutils-libs/"
TOP = "binutils-2.47/"
ARCHIVE = "distfiles/5e/binutils-2.47.tar.xz"
PATCH = "distfiles/0c/binutils-2.47-patches-1.tar.xz"
TERMS = ("GPL-3", "LGPL-3", "gcc-runtime-library-exception-3.1")


def verify_manifest_entry(lines, kind, name, data):
    prefix = f"{kind} {name} "
    expected = (
        f"{prefix}{len(data)} BLAKE2B {hashlib.blake2b(data).hexdigest()} "
        f"SHA512 {hashlib.sha512(data).hexdigest()}"
    )
    require(
        [line for line in lines if line.startswith(prefix)] == [expected],
        f"Manifest mismatch for {name}",
    )


def package_sources(src, sums, package):
    def records(table):
        return pq.read_table(
            src / (table + ".parquet"), filters=[("cpv", "=", CPV)]
        ).to_pylist()

    configs = records("configurations")
    (config,) = [c for c in configs if c["use"] == package["use"]]
    ebuild = PF + ".ebuild"
    require(
        config["base_recipe"] is False
        and config["ebuild"] == PACKAGE + ebuild
        and config["ebuild_sha256"] == sums[PACKAGE + ebuild]
        and sorted(config["files"]) == [PATCH, ARCHIVE],
        "inconsistent source selection",
    )
    sources = records("sources")
    require(
        sorted(s["file"] for s in sources) == [PATCH, ARCHIVE], "wrong CPV archives"
    )
    files = {}

    def read(path):
        data = (src / path).read_bytes()
        require(sha(data) == sums[path], f"source SHA-256 mismatch for {path}")
        files[path] = sums[path]
        return data

    manifest = read(PACKAGE + "Manifest").decode().splitlines()
    recipe = read(config["ebuild"])
    verify_manifest_entry(manifest, "EBUILD", ebuild, recipe)
    require(
        {f'LICENSE="{package["license"]}"', 'RESTRICT="!test? ( test )"', "PATCH_VER=1"}
        <= set(recipe.decode().splitlines()),
        "unexpected ebuild terms",
    )
    verify_manifest_entry(
        manifest, "MISC", "metadata.xml", read(PACKAGE + "metadata.xml")
    )
    # The package directory also contains this old AUX file. The selected
    # ebuild applies the external patchset, not the legacy file.
    aux = "binutils-libs-2.35.1-cet.patch"
    verify_manifest_entry(manifest, "AUX", aux, read(PACKAGE + "files/" + aux))
    require(aux.encode() not in recipe, "review extra patch")
    archives = []
    for row in sorted(sources, key=lambda r: r["file"] != ARCHIVE):
        path = row["file"]
        data = read(path)
        name = Path(path).name
        require(
            row["license"] == package["license"]
            and row["sha256"] == sums[path]
            and row["size"] == len(data),
            f"wrong source index row for {name}",
        )
        verify_manifest_entry(manifest, "DIST", name, data)
        archives.append(
            {
                "file": name,
                "sha256": row["sha256"],
                "size": len(data),
                "url": URL + path,
            }
        )
    return {
        "archives": archives,
        "ebuild_sha256": config["ebuild_sha256"],
        "files": files,
        "selected_configuration": config,
        "other_configurations": [c for c in configs if c != config],
    }


def verify_signature(cache, tree_file, out):
    """Optional cross-check. Neither the signature nor a key is in the installed A."""
    folder = cache / "signatures"
    if not folder.exists():
        return None
    sig = folder / "binutils-2.47.tar.xz.sig"
    key = folder / "openpgp-keys-nickc-ubuntu-20260609.asc"
    directory = "gentoo/sec-keys/openpgp-keys-binutils/"
    ebuild = "openpgp-keys-binutils-20260609.ebuild"
    manifest = tree_file(directory + "Manifest").decode().splitlines()
    recipe = tree_file(directory + ebuild)
    verify_manifest_entry(manifest, "EBUILD", ebuild, recipe)
    verify_manifest_entry(manifest, "DIST", key.name, key.read_bytes())
    verify_manifest_entry(
        tree_file(PACKAGE + "Manifest").decode().splitlines(),
        "DIST",
        sig.name,
        sig.read_bytes(),
    )
    fingerprint = "3A24BC1E8FB409FA9F14371813FCEF89DD9E3C4F"
    require(f"'{fingerprint}:nickc:ubuntu'".encode() in recipe, "wrong signing key")
    with tempfile.TemporaryDirectory(dir=out) as home:
        gpg = [
            "gpg",
            "--no-options",
            "--batch",
            "--homedir",
            home,
            "--no-autostart",
            "--no-default-keyring",
            "--keyring",
            "release.gpg",
            "--auto-key-locate",
            "clear",
            "--no-auto-key-retrieve",
        ]
        subprocess.run([*gpg, "--import", key], capture_output=True, check=True)
        result = subprocess.run(
            [*gpg, "--status-fd=1", "--verify", sig, cache / "src" / ARCHIVE],
            capture_output=True,
            check=True,
        )
    valid = [
        l.split()[2]
        for l in result.stdout.splitlines()
        if l.startswith(b"[GNUPG:] VALIDSIG ")
    ]
    require(valid == [fingerprint.encode()], "wrong Binutils signature")
    return {
        "fingerprint": fingerprint,
        "key_ebuild": directory + ebuild,
        "key_sha256": sha(key.read_bytes()),
        "signature_sha256": sha(sig.read_bytes()),
    }


def check_tree(cache, base, source, sums, flags, tree, out):
    """Cross-check the release tree inside the base. It postdates the base build."""

    def tree_file(name):
        member = base.members["/var/db/repos/" + name]
        require(member.isfile() and member.size <= 16 << 20, name)
        return base.archive.extractfile(member).read()

    require(
        tree_file("gentoo/metadata/timestamp.commit").split()[0].decode() == tree,
        "wrong embedded tree",
    )
    raw = tree_file("gentoo/metadata/md5-cache/" + CPV)
    meta = dict(line.split("=", 1) for line in raw.decode().splitlines())
    for k in ("EAPI", "IUSE", "LICENSE", "SLOT"):
        require(meta[k] == flags[k], f"tree {k} mismatch")
    require(meta["RESTRICT"] == "!test? ( test )", "unexpected RESTRICT expression")
    require(
        hashlib.md5(
            tree_file(PACKAGE + PF + ".ebuild"), usedforsecurity=False
        ).hexdigest()
        == meta["_md5_"],
        "tree ebuild checksum mismatch",
    )
    fields = meta["_eclasses_"].split()
    eclasses = dict(zip(fields[::2], fields[1::2], strict=True))
    require(set(flags["INHERITED"].split()) == eclasses.keys(), "eclass set mismatch")
    paths = {n for n in source["files"] if n.startswith("gentoo/")}
    for name, digest in eclasses.items():
        path = f"gentoo/eclass/{name}.eclass"
        verify(cache / "src" / path, sums[path])
        require(
            hashlib.md5(tree_file(path), usedforsecurity=False).hexdigest() == digest,
            path,
        )
        paths.add(path)
    paths.update("gentoo/licenses/" + term for term in TERMS)
    for path in paths:
        require(
            sha(tree_file(path)) == sums[path], f"embedded tree mismatch for {path}"
        )
    return {
        "metadata_sha256": sha(raw),
        "restrict_expression": meta["RESTRICT"],
        "src_uri": meta["SRC_URI"],
        "file_hashes": {p: sums[p] for p in paths},
        "supplemental_signature": verify_signature(cache, tree_file, out),
    }


def object_filename(elf):
    require(
        elf["e_type"] == "ET_REL" and elf["e_machine"] == "EM_X86_64",
        "expected x86-64 relocatable",
    )
    (filename,) = [
        sym.name
        for sym in elf.get_section_by_name(".symtab").iter_symbols()
        if sym["st_info"].type == "STT_FILE"
    ]
    return filename


def libiberty(data, work):
    """Match each installed archive member to both STT_FILE and DW_AT_name."""
    archive = work / "libiberty.a"
    archive.write_bytes(data)
    names = subprocess.check_output(["ar", "t", archive], text=True).splitlines()
    require(
        names and len(names) == len(set(names)),
        "missing or duplicate libiberty members",
    )
    members = {}
    for name in names:
        require(re.fullmatch(r"[\w-]+\.o", name), f"unexpected member {name}")
        raw = subprocess.check_output(["ar", "p", archive, name])
        elf = ELFFile(io.BytesIO(raw))
        filename = object_filename(elf)
        dwarf = elf.get_dwarf_info(follow_links=False)
        (cu,) = dwarf.iter_CUs()
        attrs = cu.get_top_DIE().attributes
        source = "libiberty/" + filename
        prefix = f"/var/tmp/portage/{CPV}/work/{TOP}"
        line = dwarf.line_program_for_CU(cu).header
        require(line.version == 5, "expected DWARF 5 directory numbering")
        paths = {
            posixpath.normpath(
                posixpath.join(
                    line.include_directory[f.dir_index].decode(), f.name.decode()
                )
            )
            for f in line.file_entry
        }
        require(
            filename == name[:-2] + ".c"
            and attrs["DW_AT_name"].value.decode() == prefix + source
            and prefix + source in paths,
            f"inconsistent source for {name}",
        )
        members[name] = {
            "sha256": sha(raw),
            "source": source,
            "line_files": sorted(
                p.removeprefix(prefix) for p in paths if p.startswith(prefix)
            ),
            "producer": attrs["DW_AT_producer"].value.decode(),
        }
    return members


def candidate_sources(links, local):
    """Match component-local object names and ELF file symbols before mapping templates."""
    result, scripts = {}, {}
    for link in links:
        for item in link["local_inputs"]:
            obj, digest = item["path"], item["sha256"]
            if obj.endswith(".ver"):
                scripts[f"{link['component']}/{Path(obj).name}"] = digest
            if not obj.endswith(".o"):
                continue
            match = re.fullmatch(
                r"\.libs/(?:(?:libctf(?:_nobfd)?|libsframe)_la-)?([\w-]+)\.o", obj
            )
            require(match, f"unexpected object {obj}")
            stem = match[1]
            require(
                local[digest]["stt_file"] == stem + ".c", f"wrong source file for {obj}"
            )
            # bfd/Makefile.am generates both from peXXigen.c by substitution.
            if stem in ("peigen", "pex64igen"):
                stem = "peXXigen"
            result.setdefault(link["case_id"], {})[obj] = (
                f"{link['component']}/{stem}.c"
            )
    return result, scripts


def apply_patches(patches, originals, directory):
    """Check applicability to the release only. No package code is executed."""
    for name, data in originals.items():
        require(
            re.fullmatch(r"[\w-]+/(?:[\w-]+/)?[\w-][\w.-]*", name), "unsafe patch path"
        )
        path = directory / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    for name in sorted(patches):
        subprocess.run(
            ["patch", "-s", "-p1", "--batch", "--forward", "--fuzz=0"],
            input=patches[name],
            cwd=directory,
            check=True,
        )
    require(
        b"m4_define([BFD_VERSION], [2.47.0])"
        in (directory / "bfd/version.m4").read_bytes()
        and b"cp $(TARGETLIB) ../"
        in (directory / "libiberty/Makefile.in").read_bytes(),
        "missing release or PIC change",
    )
    return {name: sha((directory / name).read_bytes()) for name in originals}


DOCUMENTS = {
    "COPYING",
    "COPYING.LIB",
    "COPYING3",
    "COPYING3.LIB",
    "README",
    "bfd/COPYING",
    "bfd/README",
    "include/COPYING",
    "include/COPYING3",
    "libiberty/COPYING.LIB",
    "libiberty/README",
    "libsframe/README",
}
NOTES = [
    (
        "Keep Gentoo's alternatives. BFD, opcodes, libctf and libsframe include GPL v3-or-later grants. "
        "Do not assume an LGPL option for every file."
    ),
    (
        "Libiberty mixes GPL and GNU Library GPL v2-or-later headers, LGPL 2.1, BSD and public-domain terms. "
        "Some grants cover linking a particular compiled file into combinations. Review the standalone archive separately."
    ),
    (
        "Check the GNU compiler exception in stack-limit.c and unlink-if-ordinary.c. "
        "The GCC Runtime Library Exception 3.1 is referenced by include/dwarf2.h and dwarf2.def only in the selected headers."
    ),
    (
        "Check bsearch_r.c's Regents conditions, the unexpanded %sccs.include.redist.c% in xatexit.c, "
        "getpwd.c's missing grant and the provenance of all included code. No blanket linking exception."
    ),
]


def comments(data):
    """Retain whole blocks, including credits and grants after the opening block."""
    start = len(data) - len(data.lstrip())
    return [
        m
        for m in re.finditer(rb"/\*.*?\*/", data, re.DOTALL)
        if m.start() == start
        or re.search(
            rb"copyright|licen[cs]e|permission|redistribution|public[ -]domain|"
            rb"written by|contributed by|adapted from|derived from|support added by|"
            rb"all rights reserved|sccs\.include|SPDX-",
            m[0],
            re.IGNORECASE,
        )
    ]


def literal_includes(name, data, files):
    """Find candidate includes in the release. No preprocessing or macro expansion."""
    for raw in re.findall(rb'^\s*#\s*include\s+["<]([^">]+)[">]', data, re.MULTILINE):
        header = raw.decode()
        for directory in (posixpath.dirname(name), "include"):
            candidate = posixpath.normpath(posixpath.join(directory, header))
            if candidate in files:
                yield candidate
                break


def source_comments(archive_path, touched, units, members, headers, scripts):
    files = {}
    with tarfile.open(archive_path, mode="r|xz") as archive:
        for entry in archive:
            if not entry.name.startswith(TOP):
                continue
            name = entry.name.removeprefix(TOP)
            if (
                name not in DOCUMENTS
                and name not in touched
                and name not in scripts
                and not re.fullmatch(
                    r"(?:libiberty|bfd|opcodes|libsframe|libctf|include)/(?:[\w.-]+/)?[\w.-]+\.(?:c|h|def|h\.in)",
                    name,
                )
            ):
                continue
            require(
                entry.isfile() and entry.size <= 16 << 20 and name not in files,
                f"bad member {name}",
            )
            files[name] = archive.extractfile(entry).read()

    sources = {name: {"sha256": sha(files[name])} for name in DOCUMENTS | touched}
    pending = units | {"bfd/bfd-in.h", "bfd/bfd-in2.h"} | scripts.keys()
    for name, digest in scripts.items():
        require(sha(files[name]) == digest, f"version script mismatch for {name}")
    pending.update(name for m in members.values() for name in m["line_files"])
    for path, header in headers.items():
        if "source" in header:
            name = header["source"]
            require(header["sha256"] == sha(files[name]), f"header mismatch for {path}")
            pending.add(name)
    blocks = {}
    while pending:
        name = pending.pop()
        data = files[name]
        selected = comments(data)
        includes = sorted(set(literal_includes(name, data, files)))
        sources[name] = {
            "sha256": sha(data),
            "comment_ranges": [m.span() for m in selected],
            "literal_includes": includes,
        }
        if selected:
            blocks[name] = b"\n\n".join(m[0] for m in selected)
        pending.update(set(includes) - sources.keys())
    require(
        units <= blocks.keys(), f"missing comments: {sorted(units - blocks.keys())}"
    )
    return (
        {name: files[name] for name in DOCUMENTS},
        {name: files[name] for name in touched},
        blocks,
        sources,
    )


def notices(src, sums, installed, static, links, local, out):
    flags = installed["flags"]
    folder = out / "W35Binutils"
    folder.mkdir()

    def save(name, data):
        require(
            data.strip() and b"\0" not in data and len(data) <= 16 << 20,
            f"bad text {name}",
        )
        path = folder / name
        path.write_bytes(data)
        return {"path": path.relative_to(out).as_posix(), "sha256": sha(data)}

    texts = {}
    for term in TERMS:
        name = "gentoo/licenses/" + term
        verify(src / name, sums[name])
        texts[term] = save(term + ".txt", (src / name).read_bytes())

    with tarfile.open(src / PATCH) as archive:
        patch_docs = {
            name: archive.extractfile(name).read()
            for name in ("README.Gentoo.patches", "patches/README.history")
        }
        patches = {
            m.name: archive.extractfile(m).read()
            for m in archive
            if m.isfile() and re.fullmatch(r"patches/[\w.+-]+\.patch", m.name)
        }
    touched = {
        p
        for data in patches.values()
        for p in re.findall(r"^diff --git a/(\S+) b/\1$", data.decode(), re.MULTILINE)
    }
    require(len(patches) == 6 and len(touched) == 22, "unexpected patch inventory")
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        members = libiberty(static, Path(tmp))
    candidates, scripts = candidate_sources(links, local)
    units = {member["source"] for member in members.values()}
    units.update(name for mapping in candidates.values() for name in mapping.values())
    docs, originals, blocks, sources = source_comments(
        src / ARCHIVE, touched, units, members, installed["headers"], scripts
    )
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        patched = apply_patches(patches, originals, Path(tmp))

    # The reviewer uses basenames. Keep component names and original paths visible.
    upstream = [
        save(name.replace("/", "-"), data) for name, data in sorted(docs.items())
    ]
    for component in sorted({name.split("/")[0] for name in blocks}):
        sections = [
            (TOP + name).encode() + b"\n\n" + blocks[name]
            for name in sorted(blocks)
            if name.startswith(component + "/")
        ]
        upstream.append(
            save(component + "-comments.txt", b"\n\n".join(sections) + b"\n")
        )
    patch_credits = [
        name.encode() + b"\n\n" + patches[name].split(b"\n---\n", 1)[0]
        for name in sorted(patches)
    ]
    upstream.append(save("Gentoo-patch-credits.txt", b"\n\n".join(patch_credits)))
    for name, data in patch_docs.items():
        upstream.append(save(name.replace("/", "-"), data))
    # The packaging files have their own copyright and license headers.
    build_files = [PACKAGE + PF + ".ebuild"] + [
        f"gentoo/eclass/{name}.eclass" for name in flags["INHERITED"].split()
    ]
    build_credits = [
        name.encode() + b"\n\n" + (src / name).read_bytes().split(b"\n\n", 1)[0]
        for name in build_files
    ]
    upstream.append(save("Gentoo-build-credits.txt", b"\n\n".join(build_credits)))
    owner = {
        "redistributable": False,
        "license": flags["LICENSE"],
        "restrict": flags["RESTRICT"],
        "texts": texts,
        "upstream": upstream,
        "exceptions": NOTES,
    }
    attribution = {
        "archive": ARCHIVE,
        "patchset": PATCH,
        "patches": {name: sha(data) for name, data in patches.items()},
        "patch_documents": {name: sha(data) for name, data in patch_docs.items()},
        "patched_files": patched,
        "source_members": sources,
        "libiberty_members": members,
        "target_source_candidates": candidates,
        "target_version_scripts": scripts,
        "permission_references": {
            phrase: sorted(
                p for p, b in blocks.items() if phrase.encode() in b" ".join(b.split())
            )
            for phrase in (
                "unlimited permission",
                "As a special exception",
                "GCC Runtime Library Exception",
            )
        },
    }
    return owner, attribution
