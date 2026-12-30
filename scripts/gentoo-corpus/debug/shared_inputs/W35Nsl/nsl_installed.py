"""Check the base VDB and the distinct release GPKG without executing either."""

import bz2
import hashlib
import io
import re
import tarfile
from pathlib import Path

import zstandard
from elftools.elf.elffile import ELFFile

from base_evidence import require, sha
from nsl_sources import CPV, DIST, EBUILD, PF, SRC_URI, manifest_entry
from owner_paths import Base, contents
from review_notices import unique

VDB = "var/db/pkg/" + CPV
LINK = "/usr/lib64/libnsl.so"
SONAME = "libnsl.so.3"
REAL = LINK + ".3.0.0"
ALIASES = (LINK, LINK + ".3")
FLAGS = ("CFLAGS", "CXXFLAGS", "INHERITED", "LICENSE", "USE")
FIELDS = (*FLAGS, "CATEGORY", "PF", "CHOST", "EAPI", "SLOT", "LDFLAGS", "IUSE", "KEYWORDS")
EXTRA = ("DEPEND", "RDEPEND", "BUILD_TIME", "PROVIDES", "NEEDED.ELF.2", "repository")
OPTIONAL = ("BINPKGMD5", "BUILD_ID", "RESTRICT", "REPO_REVISIONS")


def unpack(data, prefix):
    """Read verified GPKG members into memory. Never follow symlinks."""
    files = {}
    with tarfile.open(fileobj=io.BytesIO(data), mode="r:") as tar:
        for member in tar:
            if member.isdir():
                continue
            name = member.name.removeprefix(prefix)
            require(member.name.startswith(prefix) and name not in files, member.name)
            if member.issym() and prefix == "image/":
                files[name] = member.linkname
            else:
                require(member.isfile() and member.size <= 1 << 20, member.name)
                files[name] = tar.extractfile(member).read()
    return files


def gpkg(blob):
    files = unpack(blob, PF + "/")
    manifest = files.pop("Manifest").decode()
    require(files.keys() == {"gpkg-1", "metadata.tar.zst", "image.tar.zst"}, "GPKG members")
    for name, data in files.items():
        manifest_entry(manifest, "DATA", name, data)

    def inner(name):
        data = zstandard.ZstdDecompressor().decompress(
            files[name + ".tar.zst"], max_output_size=1 << 20, allow_extra_data=False
        )
        return unpack(data, name + "/")

    return inner("metadata"), {"/" + p: d for p, d in inner("image").items()}


def declarations(saved, values):
    # Verify literal values including an explicit empty RESTRICT. No shell.
    for key, value in values.items():
        matches = re.findall(rb"^declare (?:-x )?" + key.encode() + rb"=(.*)$", saved, re.M)
        expected = (" " if key == "INHERITED" else "") + value
        require(matches == [b'"' + expected.encode() + b'"'], f"saved {key} mismatch")


def metadata(raw, package):
    fields = {k: raw[k].decode().strip() for k in (*FIELDS, *EXTRA)}
    fields.update({k: raw[k].decode().strip() for k in OPTIONAL if k in raw})
    require(fields["CATEGORY"] + "/" + fields["PF"] == CPV, "wrong installed CPV")
    require(fields["repository"] == "gentoo" and fields["EAPI"] == "8", "recipe origin")
    require(not fields.get("RESTRICT") and package["restrict"] == "", "RESTRICT mismatch")
    for key in ("USE", "LICENSE", "IUSE", "SLOT", "CFLAGS", "CXXFLAGS", "LDFLAGS"):
        require(fields[key] == package[key.lower()], f"package {key} mismatch")
    env = raw["environment.bz2"]
    saved = dict(A=DIST, SRC_URI=SRC_URI, RESTRICT="")
    declarations(bz2.decompress(env), {k: fields[k] for k in FIELDS} | saved)
    return dict(
        fields=fields,
        saved=saved,
        restrict_file="RESTRICT" in raw,
        contents_sha256=sha(raw["CONTENTS"]),
        build_environment_sha256=sha(env),
        ebuild_sha256=sha(raw[EBUILD]),
    )


def compare_ebuilds(base, target, release):
    require(target == release, "target ebuild differs from sources")
    changes = []
    for i, (old, new) in enumerate(
        zip(base.splitlines(True), target.splitlines(True), strict=True), 1
    ):
        if old == new:
            continue
        require(
            (i == 1 and old.replace(b"1999-2023", b"1999-2025") == new)
            or (old.startswith(b'KEYWORDS="') and new.startswith(b'KEYWORDS="')),
            f"unexpected installed ebuild change at line {i}",
        )
        changes.append(dict(line=i, installed=old.decode().strip(), release=new.decode().strip()))
    require([c["line"] for c in changes] == [1, 18], "unexpected ebuild delta")
    return changes


def library(data, fields, version_script):
    elf = ELFFile(io.BytesIO(data))
    require(elf["e_type"] == "ET_DYN" and elf["e_machine"] == "EM_X86_64", "library ELF")
    dynamic = elf.get_section_by_name(".dynamic")
    require([t.soname for t in dynamic.iter_tags("DT_SONAME")] == [SONAME], "SONAME")
    needed = [t.needed for t in dynamic.iter_tags("DT_NEEDED")]
    require(
        fields["PROVIDES"] == "x86_64: " + SONAME
        and fields["NEEDED.ELF.2"] == f"X86_64;{REAL};{SONAME};;{','.join(needed)};x86_64",
        "ELF dependency mismatch",
    )
    ids = [
        n["n_desc"]
        for s in elf.iter_sections(type="SHT_NOTE")
        for n in s.iter_notes()
        if n["n_type"] == "NT_GNU_BUILD_ID"
    ]
    versions = {
        v["vd_ndx"]: [a.name for a in aux]
        for v, aux in elf.get_section_by_name(".gnu.version_d").iter_versions()
    }
    symbols = elf.get_section_by_name(".gnu.version")
    exports = []
    for i, symbol in enumerate(elf.get_section_by_name(".dynsym").iter_symbols()):
        if symbol["st_info"]["type"] == "STT_FUNC" and symbol["st_shndx"] != "SHN_UNDEF":
            require(versions[symbols.get_symbol(i)["ndx"]] == ["LIBNSL_2.0"], "symbol version")
            exports.append(symbol.name)
    names = re.findall(r"^\s+(\w+);$", version_script.decode(), re.M)
    require(
        version_script.startswith(b"LIBNSL_2.0 {")
        and sorted(exports) == sorted(names)
        and len(names) == 43,
        "version script exports",
    )
    return dict(
        path=REAL,
        sha256=sha(data),
        size=len(data),
        soname=SONAME,
        needed=needed,
        build_ids=ids,
        symbol_version="LIBNSL_2.0",
        exported_functions=sorted(exports),
    )


def image_files(raw, image, interfaces, upstream):
    claims = unique((c["path"], c) for c in contents(CPV, raw["CONTENTS"]))
    require(claims.keys() == image.keys(), "CONTENTS paths")
    for path, claim in claims.items():
        data = image[path]
        if path in ALIASES:
            require(data == claim.get("target") == Path(REAL).name, f"link mismatch {path}")
        else:
            require(
                isinstance(data, bytes)
                and claim.get("md5") == hashlib.md5(data, usedforsecurity=False).hexdigest(),
                f"CONTENTS mismatch {path}",
            )
    for name in interfaces:
        require(image["/usr/include/" + name.removeprefix("src/")] == upstream[name], name)
    for name in ("README", "NEWS"):
        require(bz2.decompress(image[f"/usr/share/doc/{PF}/{name}.bz2"]) == upstream[name], name)
    pc = image["/usr/lib64/pkgconfig/libnsl.pc"]
    require(b"Version: 2.0.1\n" in pc and b"Libs: -L/usr/lib64 -lnsl\n" in pc, "libnsl.pc")
    return {path: c["line"] for path, c in claims.items()}


def base_files(tar_path, shared, paths, root_links):
    with tarfile.open(tar_path, "r:") as tar:
        base = Base(tar)

        def read(path):
            m = base.members[path]
            require(m.isfile() and m.size < 1 << 20, f"invalid base member {path}")
            return tar.extractfile(m).read()

        for link in root_links:
            m = base.members[link["link"]]
            require(m.issym() and m.linkname == link["target"], "pilot root symlink")
        prefix = "/" + VDB + "/"
        raw = {
            k: read(prefix + k)
            for k in (*FIELDS, *EXTRA, *OPTIONAL, "environment.bz2", EBUILD, "CONTENTS")
            if prefix + k in base.members
        }
        image = {}
        for claim in contents(CPV, raw["CONTENTS"]):
            path = claim["path"]
            require(base.claims[path] == [claim], f"ambiguous base owner {path}")
            m = base.members[path]
            image[path] = m.linkname if m.issym() else read(path)
        require(image[REAL] == shared, "base and release shared bytes differ")
        for path, record in paths.items():
            check = base.inspect(path, item=dict(record, real=record["real_path"]))
            require(check["owner"] == CPV and check["real"] == REAL, f"base mismatch {path}")
        other = base.inspect(LINK + ".1")
        require(
            other.get("base_owner") == "sys-libs/glibc-2.43-r7" and LINK + ".2" not in base.members,
            "unexpected other ABI",
        )
        return raw, image, other["claims"][0]
