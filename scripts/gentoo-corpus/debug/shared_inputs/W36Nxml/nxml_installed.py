"""Inspect release GPKGs and ELF records in memory. Never run saved shell code."""

import bz2
import hashlib
import io
import re
import tarfile
from pathlib import Path

import zstandard
from elftools.elf.elffile import ELFFile
from nxml_inputs import (
    CPV,
    DEPENDENCY,
    INHERITED,
    LIB,
    LIB_SHA,
    PF,
    REAL,
    SONAME,
    TREE,
    USE,
    parse,
    require,
    sha,
    unique,
)
from nxml_sources import LICENSE, SRC_URI, TARBALL, check_manifest, generated

LINKS = {name: Path(REAL).name for name in (LIB, LIB + ".0")}
FIELDS = (
    "SLOT",
    "USE",
    "IUSE",
    "LICENSE",
    "BUILD_TIME",
    "repository",
    "KEYWORDS",
    "CFLAGS",
    "CXXFLAGS",
    "LDFLAGS",
    "CHOST",
    "EAPI",
    "INHERITED",
)


def md5(data):
    # Portage BINPKGMD5 and CONTENTS identifiers only. SHA-256 pins the objects.
    return hashlib.md5(data, usedforsecurity=False).hexdigest()


def members(blob, root):
    result = {}
    with tarfile.open(fileobj=io.BytesIO(blob), mode="r:") as tar:
        for entry in tar:
            if entry.isdir():
                continue
            prefix, sep, name = entry.name.partition("/")
            require(
                prefix == root
                and sep
                and name
                and Path(name).as_posix() == name
                and not name.startswith("/")
                and ".." not in Path(name).parts
                and name not in result,
                f"invalid {root} member: {entry.name}",
            )
            if root == "image" and entry.issym():
                result[name] = entry.linkname
            else:
                require(entry.isfile(), f"non-file: {entry.name}")
                result[name] = tar.extractfile(entry).read()
    return result


def gpkg(blob, cpv, build=None):
    """Separate a runtime dependency (numbered build) from the target snapshot."""
    category, pf = cpv.split("/")
    prefix = pf if build is None else f"{pf}-{build}"
    outer = members(blob, prefix)
    manifest = outer.pop("Manifest")
    require(
        outer.keys() == {"gpkg-1", "image.tar.zst", "metadata.tar.zst"}
        and len(manifest.splitlines()) == 3,
        "GPKG inventory",
    )
    for name, raw in outer.items():
        check_manifest(manifest, "DATA", name, raw)

    def inner(name):
        raw = zstandard.ZstdDecompressor().decompress(
            outer[name + ".tar.zst"], max_output_size=4 << 20, allow_extra_data=False
        )
        return members(raw, name)

    meta = inner("metadata")
    require(
        meta["CATEGORY"].decode().strip() == category
        and meta["PF"].decode().strip() == pf
        and meta.get("BUILD_ID", b"").decode().strip() == (build or "")
        and parse(meta["REPO_REVISIONS"]) == {"gentoo": TREE},
        f"GPKG identity: {cpv}",
    )
    image = {"/" + name: raw for name, raw in inner("image").items()}
    return meta, image


def elf(raw, kind):
    f = ELFFile(io.BytesIO(raw))
    require(
        f.elfclass == 64
        and f.little_endian
        and f["e_type"] == kind
        and f["e_machine"] == "EM_X86_64",
        f"expected x86-64 {kind}",
    )
    return f


def file_symbols(raw, kind="ET_REL"):
    symbols = elf(raw, kind).get_section_by_name(".symtab")
    require(symbols is not None, "missing symbol table")
    return [s.name for s in symbols.iter_symbols() if s["st_info"]["type"] == "STT_FILE"]


def dynamic(raw):
    f = elf(raw, "ET_DYN")
    [build_id] = [
        n["n_desc"]
        for n in f.get_section_by_name(".note.gnu.build-id").iter_notes()
        if n["n_type"] == "NT_GNU_BUILD_ID"
    ]
    dynamic = f.get_section_by_name(".dynamic")
    names = [tag.soname for tag in dynamic.iter_tags("DT_SONAME")]
    require(len(names) <= 1, "ambiguous SONAME")
    needed = [tag.needed for tag in dynamic.iter_tags("DT_NEEDED")]
    symbols = list(f.get_section_by_name(".dynsym").iter_symbols())
    exports = sorted(s.name for s in symbols if s["st_shndx"] != "SHN_UNDEF")
    imports = sorted(
        s.name
        for s in symbols
        if s["st_shndx"] == "SHN_UNDEF" and s.name.lstrip("_").startswith("nxml")
    )
    return {
        "size": len(raw),
        "sha256": sha(raw),
        "build_id": build_id,
        "soname": next(iter(names), ""),
        "needed": needed,
        "exports": exports,
        "nxml_imports": imports,
    }


def allocated(raw):
    """Address, type, flags, size and contents of every SHF_ALLOC section."""
    return unique(
        (s.name, (s["sh_addr"], s["sh_type"], s["sh_flags"], s["sh_size"], sha(s.data())))
        for s in elf(raw, "ET_DYN").iter_sections()
        if s["sh_flags"] & 2
    )


def installed_elf(meta, image, path):
    info = dynamic(image[path])
    expected = f"X86_64;{path};{info['soname']};;{','.join(info['needed'])};x86_64"
    require(meta["NEEDED.ELF.2"].decode().splitlines() == [expected], f"NEEDED.ELF.2: {path}")
    return dict(path=path, **info)


def check_contents(contents, image):
    seen = set()
    for line in contents.decode().splitlines():
        kind, path, *fields = line.split()
        if kind == "dir":
            continue
        require(path not in seen and path in image, f"CONTENTS path: {path}")
        seen.add(path)
        data = image[path]
        if isinstance(data, bytes):
            require(kind == "obj" and fields[:-1] == [md5(data)], f"CONTENTS hash: {path}")
        else:
            require(kind == "sym" and fields[:-1] == ["->", data], f"CONTENTS link: {path}")
    require(seen == image.keys(), "missing CONTENTS entries")


def declarations(env, flags):
    # These two EAPI 9 environments use 'declare -- A', not the usual '-x'.
    text = bz2.decompress(env)
    expected = {
        key: flags[key]
        for key in (
            "CHOST",
            "CFLAGS",
            "CXXFLAGS",
            "LDFLAGS",
            "SLOT",
            "LICENSE",
            "USE",
            "IUSE",
            "INHERITED",
            "KEYWORDS",
            "EAPI",
        )
    }
    expected.update(A=TARBALL, SRC_URI=SRC_URI, RESTRICT="")
    for field, value in expected.items():
        pattern = rb"^declare (?:-[x-] )?" + field.encode() + rb'="([^"\n]*)"$'
        matches = re.findall(pattern, text, re.MULTILINE)
        require(
            len(matches) == 1 and matches[0].strip() == value.encode(),
            f"saved environment mismatch: {field}",
        )
    return expected


def installation(blob, package, files, ebuild, dependency):
    build = "1" if dependency else None
    meta, image = gpkg(blob, CPV, build)
    flags = {key: meta[key].decode().strip() for key in FIELDS}
    require(
        meta[PF + ".ebuild"] == ebuild
        and "RESTRICT" not in meta
        and flags["EAPI"] == "9"
        and flags["CHOST"] == "x86_64-pc-linux-gnu"
        and flags["INHERITED"] == INHERITED
        and flags["repository"] == "gentoo"
        and flags["LICENSE"] == LICENSE
        and flags["USE"] == USE
        and all(
            flags[k] == package[k.lower()]
            for k in ("SLOT", "LICENSE", "IUSE", "USE", "CFLAGS", "CXXFLAGS", "LDFLAGS")
        ),
        "installed recipe or package metadata mismatch",
    )
    if dependency:
        require(sha(blob) == DEPENDENCY and "CONTENTS" not in meta, "dependency GPKG")
        flags.update(BUILD_ID=build, BINPKGMD5=md5(blob))
    else:
        check_contents(meta["CONTENTS"], image)
    env = meta["environment.bz2"]
    saved = declarations(env, flags)

    docs = "/usr/share/doc/" + PF + "/"
    expected = {**generated(files), docs + "AUTHORS": files["AUTHORS"], **LINKS}
    for key, raw in expected.items():
        require(image[key] == raw, f"installed file or link: {key}")
    for name in ("README", "ChangeLog"):
        path = docs + name + ".bz2"
        require(bz2.decompress(image[path]) == files[name], f"installed {name}")
        expected[path] = image[path]
    require(image.keys() == {*expected, REAL}, "unexpected installed file set")
    info = installed_elf(meta, image, REAL)
    deps = {
        key: meta[key].decode().strip()
        for key in ("BDEPEND", "DEPEND", "RDEPEND", "PROVIDES", "REQUIRES", "DEFINED_PHASES")
    }
    require(
        info["soname"] == SONAME
        and info["needed"] == ["libcurl.so.4", "libc.so.6"]
        and deps["PROVIDES"] == "x86_64: " + info["soname"]
        and deps["REQUIRES"] == "x86_64: " + " ".join(sorted(info["needed"]))
        and deps["DEPEND"] == "net-misc/curl"
        and deps["RDEPEND"] == "net-misc/curl >=sys-libs/glibc-2.43-r7"
        and deps["DEFINED_PHASES"] == "compile configure install prepare"
        and (info["sha256"] == LIB_SHA) is dependency,
        "unexpected installed libnxml",
    )
    location = (PF + "-1" if dependency else PF) + "/metadata.tar.zst!metadata"
    record = {
        "cpv": CPV,
        "location": location,
        "flags": flags,
        "metadata": deps,
        "gpkg_sha256": sha(blob),
        "build_environment_sha256": sha(env),
        "ebuild_sha256": sha(ebuild),
        "saved": saved,
        "contents_sha256": sha(meta["CONTENTS"]) if "CONTENTS" in meta else None,
        "symlinks": LINKS,
        "elf": info,
        "files": {k: sha(v) for k, v in image.items() if isinstance(v, bytes)},
    }
    return record, image[REAL]
