"""Verify both Expat installations and relate the release target to its ELF links."""

import bz2
import io
import re
import tarfile
from pathlib import Path

import zstandard
from elftools.elf.elffile import ELFFile

import owner_paths
from base_evidence import require, sha
from expat_sources import ARCHIVE, CPV, EBUILD, PF, UPSTREAM, manifest_entry, match_installed, md5
from review_notices import decode, unique

LIB = "/usr/lib64/libexpat.so.1.14.0"
WIDE = "/usr/lib64/libexpatw.so.1.14.0"
TOOL = "/usr/bin/xmlwf"
VDB = "/var/db/pkg/" + CPV + "/"
FLAGS = "SLOT USE IUSE LICENSE BUILD_TIME repository KEYWORDS CFLAGS CXXFLAGS LDFLAGS CHOST EAPI INHERITED RESTRICT"
BASE_ONLY = ("BINPKGMD5", "BUILD_ID")


def base_files(base):
    def read(name):
        m = base.members[name]
        require(m.isfile() and m.size <= 16 << 20, f"expected regular member {name}")
        return base.archive.extractfile(m).read()

    meta = {k.removeprefix(VDB): read(k) for k in base.members if k.startswith(VDB)}
    image = {}
    for claim in owner_paths.contents(CPV, meta["CONTENTS"]):
        path = claim["path"]
        require(base.claims[path] == [claim], f"ambiguous installed path {path}")
        member = base.members[path]
        image[path] = member.linkname if member.issym() else read(path)
    return meta, image, read


def package(raw):
    """Read validated GPKG members in memory. Never materialize image paths or links."""

    def unpack(data, prefix):
        with tarfile.open(fileobj=io.BytesIO(data), mode="r:") as archive:
            for m in archive:
                if m.isdir():
                    continue
                require(
                    m.name.startswith(prefix + "/") and (m.isfile() or m.issym()),
                    f"unexpected member {m.name}",
                )
                yield (
                    m.name[len(prefix) + 1 :],
                    m.linkname if m.issym() else archive.extractfile(m).read(),
                )

    outer = unique(unpack(raw, PF))
    manifest = outer.pop("Manifest")
    require(
        outer.keys() == {"gpkg-1", "metadata.tar.zst", "image.tar.zst"} and not outer["gpkg-1"],
        "expected Expat GPKG",
    )
    for name, data in outer.items():
        manifest_entry(manifest, "DATA", name, data)

    def inner(kind):
        data = zstandard.ZstdDecompressor().decompress(
            outer[kind + ".tar.zst"], max_output_size=4 << 20, allow_extra_data=False
        )
        return unique(unpack(data, kind))

    return inner("metadata"), {"/" + k: v for k, v in inner("image").items()}


def settings(meta, base):
    flags = {k: meta[k].decode().strip() for k in FLAGS.split() + (list(BASE_ONLY) if base else [])}
    saved = bz2.decompress(meta["environment.bz2"])
    expected = {
        k: flags[k]
        for k in (
            "CFLAGS",
            "CXXFLAGS",
            "CHOST",
            "LDFLAGS",
            "EAPI",
            "INHERITED",
            "USE",
            "LICENSE",
            "SLOT",
            "IUSE",
            "RESTRICT",
        )
    }
    expected.update(A=ARCHIVE, SRC_URI=UPSTREAM, PF=PF, PN="expat", PV="2.11.0")
    for k, value in expected.items():
        values = re.findall(rb"^declare (?:-x )?" + k.encode() + rb'="([^"\n]*)"$', saved, re.M)
        require(len(values) == 1 and values[0].decode().strip() == value, f"saved {k} differs")
    require(
        meta["CATEGORY"].strip() == b"dev-libs"
        and meta["PF"].strip().decode() == PF
        and flags["repository"] == "gentoo",
        "wrong installed package",
    )
    return flags


def elf_info(data):
    elf = ELFFile(io.BytesIO(data))
    require(elf["e_machine"] == "EM_X86_64" and elf["e_type"] == "ET_DYN", "expected amd64 ELF")
    [build] = [
        n["n_desc"]
        for n in elf.get_section_by_name(".note.gnu.build-id").iter_notes()
        if n["n_type"] == "NT_GNU_BUILD_ID"
    ]
    dynamic = elf.get_section_by_name(".dynamic")
    return dict(
        sha256=sha(data),
        size=len(data),
        build_id=build,
        soname="".join(t.soname for t in dynamic.iter_tags("DT_SONAME")),
        needed=[t.needed for t in dynamic.iter_tags("DT_NEEDED")],
        text_sha256=sha(elf.get_section_by_name(".text").data()),
    )


def symbols(image, files):
    """Compare names, since these builds do not define ELF symbol versions."""
    config = image["/usr/include/expat_config.h"].splitlines()
    require(
        b"#define XML_DTD 1" in config and b"#define XML_GE 1" in config,
        "unexpected XML configuration",
    )
    template = files["lib/libexpat.map.in"]
    expanded = template.replace(b"@_EXPAT_COMMENT_DTD_OR_GE@", b"")
    # Ignore the commented-out XML_GetAttributeInfo.
    names = sorted(re.findall(r"^[ \t]+(XML_\w+);$", expanded.decode(), re.M))
    imports = []
    for path in (LIB, WIDE, TOOL):
        elf = ELFFile(io.BytesIO(image[path]))
        dyn = elf.get_section_by_name(".dynsym")
        if path == TOOL:
            imports = sorted(
                s.name
                for s in dyn.iter_symbols()
                if s["st_shndx"] == "SHN_UNDEF" and s.name.startswith("XML_")
            )
            require(imports and set(imports) <= set(names), "unexpected xmlwf API")
        else:
            exports = sorted(
                s.name
                for s in dyn.iter_symbols()
                if s["st_shndx"] != "SHN_UNDEF" and s["st_info"]["type"] == "STT_FUNC"
            )
            require(
                exports == names and not elf.get_section_by_name(".gnu.version_d"),
                f"export mismatch for {path}",
            )
    return dict(map_sha256=sha(template), library_exports=names, xmlwf_imports=imports)


def installation(meta, image, flags, files, ebuild):
    require(sha(meta[EBUILD]) == ebuild, "wrong installed ebuild")
    claims = unique((x["path"], x) for x in owner_paths.contents(CPV, meta["CONTENTS"]))
    require(claims.keys() == image.keys(), "image and CONTENTS differ")
    links, regular = {}, {}
    for path, data in image.items():
        claim = claims[path]
        if isinstance(data, str):
            require(claim.get("target") == data, f"wrong symlink {path}")
            links[path] = data
        else:
            require(claim.get("md5") == md5(data), f"wrong CONTENTS digest {path}")
            regular[path] = dict(sha256=sha(data), size=len(data), line=claim["line"])
    require(
        links == {p.rsplit(".", n)[0]: Path(p).name for p in (LIB, WIDE) for n in (2, 3)},
        "expected both direct Expat symlinks per library",
    )
    require(
        not any(p.endswith((".a", ".la")) for p in image), "unexpected static or libtool archive"
    )
    for name in ("expat", "expatw"):
        pc = image[f"/usr/lib64/pkgconfig/{name}.pc"].splitlines()
        require(
            b"Version: 2.11.0" in pc and b"Libs: -L${libdir} -l" + name.encode() in pc,
            f"wrong pkg-config library {name}",
        )

    elfs = {p: elf_info(b) for p, b in image.items() if p in regular and b.startswith(b"\x7fELF")}
    require(elfs.keys() == {LIB, WIDE, TOOL}, "unexpected Expat executables")
    lines = []
    for path, info in elfs.items():
        soname = "" if path == TOOL else Path(path).name.rsplit(".", 2)[0]
        needed = ["libexpat.so.1", "libc.so.6"] if path == TOOL else ["libc.so.6"]
        require(info["soname"] == soname and info["needed"] == needed, f"ELF role mismatch {path}")
        lines.append(f"X86_64;{path};{soname};;{','.join(needed)};x86_64")
    require(sorted(meta["NEEDED.ELF.2"].decode().splitlines()) == sorted(lines), "NEEDED.ELF.2")
    return dict(
        flags=flags,
        ebuild_sha256=ebuild,
        build_environment_sha256=sha(meta["environment.bz2"]),
        contents_sha256=sha(meta["CONTENTS"]),
        repo_revisions=decode(meta["REPO_REVISIONS"]),
        rdepend=meta["RDEPEND"].decode().strip(),
        saved_A=ARCHIVE,
        src_uri=UPSTREAM,
        files=regular,
        symlinks=links,
        elf=elfs,
        symbols=symbols(image, files),
        source_matches=match_installed(files, image),
    )


def shipped(rows, runtime, image, files, objects):
    """Check release link outputs against GPKG placement and the package's local inputs."""
    paths = unique((e["case_id"], e["path"]) for e in runtime["outputs"])
    outputs = unique((r["case_id"], r) for r in rows if r["role"] == "shipped")
    require(
        paths.keys() == outputs.keys() and sorted(paths.values()) == sorted(image["elf"]),
        "shipped output coverage",
    )
    links = {}
    for cid, row in sorted(outputs.items()):
        path = paths[cid]
        elf = image["elf"][path]
        require(
            row["exit"] == 0
            and row["output_kind"] == "dyn"
            and row["flavor"] == "lld"
            and row["origin"] == "full-build"
            and row["machine"] == "x86-64"
            and row["output"] == ".libs/" + Path(path).name
            and row["output_build_id"] == elf["build_id"],
            f"release output mismatch {cid}",
        )
        sources = []
        for item in row["inputs"]:
            name = item["path"]
            if name.startswith("/"):
                continue
            data = objects[item["sha256"]]
            require(name in row["args"] and len(data) == item["size"], f"bad input {name}")
            if name == "../lib/.libs/libexpat.so":
                # The xmlwf link captured the narrow DSO before installation.
                before = elf_info(data)
                after = image["elf"][LIB]
                require(
                    path == TOOL
                    and all(
                        before[k] == after[k]
                        for k in ("build_id", "text_sha256", "needed", "soname")
                    ),
                    "pre-install library",
                )
                sources.append(dict(input=name, **before))
                continue
            obj = ELFFile(io.BytesIO(data))
            require(obj["e_type"] == "ET_REL" and obj["e_machine"] == "EM_X86_64", name)
            [file] = [
                s.name
                for s in obj.get_section_by_name(".symtab").iter_symbols()
                if s["st_info"]["type"] == "STT_FILE"
            ]
            folder = "xmlwf" if path == TOOL and file != "xcs.c" else "lib"
            src = folder + "/" + file
            require(
                Path(name).stem.removeprefix("xmlwf-") + ".c" == file
                and src in files
                and (
                    file.encode() in files[folder + "/Makefile.am"]
                    or (file == "unixfilemap.c" and b"@FILEMAP@.c" in files["xmlwf/Makefile.am"])
                ),
                f"object source mismatch {name}",
            )
            sources.append(
                dict(
                    input=name,
                    sha256=item["sha256"],
                    member=PF + "/" + src,
                    member_sha256=sha(files[src]),
                )
            )
        links[path] = {k: v for k, v in row.items() if k not in ("args", "inputs")}
        links[path]["local_inputs"] = sources
    [narrow] = [i for i in links[TOOL]["local_inputs"] if "build_id" in i]
    require(
        narrow["sha256"] == links[LIB]["output_sha256"]
        and narrow["size"] == links[LIB]["output_size"],
        "xmlwf input differs from narrow link output",
    )
    return links
