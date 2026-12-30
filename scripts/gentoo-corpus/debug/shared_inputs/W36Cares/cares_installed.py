"""Compare the base VDB, dependency bytes and the distinct c-ares release target."""

import bz2
import hashlib
import io
import json
import re
import tarfile
from collections import Counter
from pathlib import Path

import owner_paths
import zstandard
from base_evidence import require, sha
from elftools.elf.elffile import ELFFile
from review_owners import unique
from shared_inputs.Curl import extract as curl
from validate import PINS, decode_member

CP = "net-dns/c-ares"
PF = "c-ares-1.34.9"
CPV = "net-dns/" + PF
ARCHIVE = PF + ".tar.gz"
EBUILD = PF + ".ebuild"
VDB = "var/db/pkg/" + CPV
LIB = "/usr/lib64/libcares.so"
REAL = LIB + ".2.19.8"
SHARED = "b2728f0bb0962033c360176a9a9ead012cad453e2a9db3990bd65b2787a282b5"
PACKAGE = "918a8cf2bec74cb0f803eb17f72bdc48d6734ee8b0b35d79610d7c1388aec5d7"
CASE = "ef190f34bc290700948592f5"
REPO = "/var/db/repos/gentoo/"
DETAILS = ["DESCRIPTION", "HOMEPAGE", "BDEPEND", "RDEPEND"]
FIELDS = [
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
    "RESTRICT",
]


def frame(data, start, obj):
    """The byte ranges include 512-byte tar headers. Offsets name frame starts."""
    offset = obj["offset"] - start
    size = obj["stored_size"]
    require(512 <= offset <= len(data) - size, "range outside downloaded bytes")
    header = tarfile.TarInfo.frombuf(data[offset - 512 : offset], "utf-8", "strict")
    require(
        header.isfile() and header.size == size and header.name == obj["sha256"] + ".zst",
        "invalid pack member",
    )
    raw = decode_member(data[offset : offset + size], obj["size"])
    require(len(raw) == obj["size"] and sha(raw) == obj["sha256"], "object mismatch")
    return raw


def regular(archive, entry):
    require(entry.isfile() and entry.size <= 16 << 20, f"invalid member {entry.name}")
    return archive.extractfile(entry).read()


def unpack(data, prefix, links=False):
    result = {}
    with tarfile.open(fileobj=io.BytesIO(data), mode="r:") as archive:
        for entry in archive:
            if entry.isdir():
                continue
            name = entry.name.removeprefix(prefix + "/")
            require(
                name != entry.name
                and name not in result
                and not name.startswith("/")
                and ".." not in name.split("/"),
                f"unexpected member {entry.name}",
            )
            if links and entry.issym():
                result[name] = entry.linkname
            else:
                result[name] = regular(archive, entry)
    return result


def gpkg(data):
    outer = unpack(data, PF)
    manifest = outer.pop("Manifest")
    require(outer.keys() == {"gpkg-1", "metadata.tar.zst", "image.tar.zst"}, "GPKG layout")
    rows = []
    for name, value in outer.items():
        rows.append(
            f"DATA {name} {len(value)} SHA512 {hashlib.sha512(value).hexdigest()} "
            f"BLAKE2B {hashlib.blake2b(value).hexdigest()}"
        )
    require(sorted(manifest.decode().splitlines()) == sorted(rows), "GPKG manifest")

    def read(part):
        blob = zstandard.ZstdDecompressor().decompress(
            outer[part + ".tar.zst"], max_output_size=8 << 20, allow_extra_data=False
        )
        return unpack(blob, part, links=part == "image")

    return read("metadata"), {"/" + name: v for name, v in read("image").items()}


def md5(data):
    return hashlib.md5(data, usedforsecurity=False).hexdigest()


def package(metadata, image, release, base=False):
    details = {key: metadata[key].decode().strip() for key in DETAILS}
    require(
        details
        == {
            "DESCRIPTION": "C library that resolves names asynchronously",
            "HOMEPAGE": "https://c-ares.org/",
            "BDEPEND": ">=app-portage/elt-patches-20250306",
            "RDEPEND": ">=sys-libs/glibc-2.43-r4" if base else ">=sys-libs/glibc-2.43-r7",
        },
        "installed package description or dependencies",
    )
    fields = FIELDS + (["BINPKGMD5", "BUILD_ID"] if base else [])
    flags = {k: metadata[k].decode().strip() for k in fields}
    require(
        metadata["CATEGORY"].strip() == b"net-dns"
        and metadata["PF"].strip() == PF.encode()
        and flags["repository"] == "gentoo"
        and flags["CHOST"] == "x86_64-pc-linux-gnu"
        and flags["EAPI"] == "8"
        and flags["SLOT"] == "0/2"
        and flags["LICENSE"] == "MIT ISC"
        and flags["RESTRICT"] == "test"
        and flags["USE"] == "abi_x86_64 amd64 elibc_glibc kernel_linux",
        "installed identity or flags",
    )
    for key in ["CFLAGS", "CXXFLAGS", "LDFLAGS", "USE", "IUSE", "LICENSE", "RESTRICT", "SLOT"]:
        require(flags[key] == release[key.lower()], f"release mismatch {key}")
    revisions = json.loads(metadata["REPO_REVISIONS"])
    require(revisions == ({} if base else {"gentoo": PINS["tree"]}), "REPO_REVISIONS")
    saved = bz2.decompress(metadata["environment.bz2"])
    # Only compare literal declarations. Never evaluate a saved environment.
    expected = dict(flags, A=ARCHIVE, CATEGORY="net-dns", PF=PF)
    for key in ["A", "CATEGORY", "PF", *FIELDS]:
        if key in ("BUILD_TIME", "repository"):
            continue
        values = re.findall(rb"^declare (?:-x )?" + key.encode() + rb"=(.*)$", saved, re.M)
        require(
            len(values) == 1
            and values[0].startswith(b'"')
            and values[0].endswith(b'"')
            and values[0][1:-1].decode().strip() == expected[key],
            f"saved {key}",
        )
    claims = unique((r["path"], r) for r in owner_paths.contents(CPV, metadata["CONTENTS"]))
    require(claims.keys() == image.keys(), "incomplete installed image")
    for path, claim in claims.items():
        if claim["kind"] == "obj":
            require(md5(image[path]) == claim["md5"], f"CONTENTS mismatch {path}")
        else:
            require(image[path] == claim["target"], f"CONTENTS symlink {path}")
    require(
        {k: v for k, v in image.items() if isinstance(v, str)}
        == {LIB: Path(REAL).name, LIB + ".2": Path(REAL).name}
        and metadata["NEEDED.ELF.2"].decode().strip()
        == f"X86_64;{REAL};libcares.so.2;;libc.so.6;x86_64"
        and metadata["PROVIDES"].strip() == b"x86_64: libcares.so.2"
        and metadata["REQUIRES"].strip() == b"x86_64: libc.so.6",
        "installed SONAME, links or dependencies",
    )
    return {
        "flags": flags,
        "metadata": details,
        "repo_revisions": revisions,
        "ebuild_sha256": sha(metadata[EBUILD]),
        "build_environment_sha256": sha(metadata["environment.bz2"]),
        "contents_sha256": sha(metadata["CONTENTS"]),
        "installed_entries": len(claims),
        "library_claims": [claims[k] for k in (LIB, LIB + ".2", REAL)],
        "saved_archives": [ARCHIVE],
    }


def base_image(base, aliases):
    """Resolve exact public spellings, retaining the VDB evidence for each."""

    def value(path):
        return regular(base.archive, base.members[path])

    names = (
        FIELDS
        + DETAILS
        + [
            "BINPKGMD5",
            "BUILD_ID",
            "CATEGORY",
            "PF",
            "REPO_REVISIONS",
            "NEEDED.ELF.2",
            "PROVIDES",
            "REQUIRES",
            "CONTENTS",
            "environment.bz2",
            EBUILD,
        ]
    )
    metadata = {n: value(f"/{VDB}/{n}") for n in names}
    image = {}
    for claim in owner_paths.contents(CPV, metadata["CONTENTS"]):
        path = claim["path"]
        require(base.claims[path] == [claim], f"ambiguous base owner {path}")
        entry = base.members[path]
        image[path] = entry.linkname if entry.issym() else value(path)
    for path, item in aliases.items():
        proof = base.inspect(path, item=dict(item, real=item["real_path"]))
        require(
            not proof["issues"] and proof["owner"] == CPV and proof["real"] == REAL,
            f"unverified base alias {path}",
        )
    curl_bytes = value(curl.REAL)
    require(
        sha(curl_bytes) == curl.DIGEST and "libcares.so.2" in needed(elf(curl_bytes)),
        "libcurl dependency",
    )
    return metadata, image


def elf(data, kind="ET_DYN"):
    obj = ELFFile(io.BytesIO(data))
    require(
        obj["e_type"] == kind
        and obj["e_machine"] == "EM_X86_64"
        and obj.elfclass == 64
        and obj.little_endian,
        "wrong ELF type",
    )
    return obj


def needed(obj):
    return [tag.needed for tag in obj.get_section_by_name(".dynamic").iter_tags("DT_NEEDED")]


def library(data):
    obj = elf(data)
    (soname,) = obj.get_section_by_name(".dynamic").iter_tags("DT_SONAME")
    (note,) = obj.get_section_by_name(".note.gnu.build-id").iter_notes()
    require(soname.soname == "libcares.so.2" and needed(obj) == ["libc.so.6"], "ELF dependencies")
    exports = sorted(
        s.name
        for s in obj.get_section_by_name(".dynsym").iter_symbols()
        if s["st_shndx"] != "SHN_UNDEF"
    )
    return {
        "sha256": sha(data),
        "size": len(data),
        "build_id": note.n_desc,
        "soname": soname.soname,
        "needed": needed(obj),
        "exports": len(exports),
        "export_names_sha256": sha("\n".join(exports).encode()),
    }


def sections(data):
    return unique(
        (s.name, (s["sh_addr"], s["sh_flags"], s.data()))
        for s in elf(data).iter_sections()
        if s["sh_flags"] & 2
    )


def installations(base, aliases, objects, linked, release):
    metadata, image = base_image(base, aliases)
    target_md, target = gpkg(objects[PACKAGE])
    installed = package(metadata, image, release, base=True)
    other = package(target_md, target, release)
    require(metadata[EBUILD] == target_md[EBUILD], "different installed recipes")
    require(
        image[REAL] == objects[SHARED]
        and image.keys() == target.keys()
        and {p for p in image if image[p] != target[p]} == {REAL},
        "base/target images",
    )
    installed["library"] = library(image[REAL])
    other["library"] = library(target[REAL])
    raw = objects[linked["output_sha256"]]
    pre = library(raw)
    allocated = sections(raw)
    require(
        pre["build_id"] == other["library"]["build_id"] == linked["output_build_id"]
        and pre["build_id"] != installed["library"]["build_id"]
        and pre["size"] == linked["output_size"]
        and raw != target[REAL]
        and allocated == sections(target[REAL])
        and pre["export_names_sha256"] == installed["library"]["export_names_sha256"],
        "link output and installed libraries",
    )
    other.update(pre_install=pre, matching_allocated_sections=len(allocated))
    return installed, other, metadata, image


def units(files, linked, objects):
    """Tie each release object to an archive path without inferring source bytes from names."""
    make = files["src/lib/Makefile.inc"]
    sources = re.findall(rb"([\w./]+\.c)\b", make.split(b"HHEADERS =")[0])
    members = ["src/lib/" + name.decode() for name in sources]
    inputs = [(index, i) for index, i in enumerate(linked["inputs"]) if not i["owner"]]
    require(
        len(members) == len(set(members)) == len(inputs) == 91
        and set(members) == {n for n in files if n.startswith("src/lib/") and n.endswith(".c")}
        and b"libcares_la_SOURCES = $(CSOURCES) $(HHEADERS)" in files["src/lib/Makefile.am"],
        "library source inventory",
    )
    raw = elf(objects[linked["output_sha256"]])
    symbols = list(raw.get_section_by_name(".symtab").iter_symbols())
    require(
        Counter(s.name for s in symbols if s["st_info"]["type"] == "STT_FILE")
        == Counter(Path(n).name for n in members),
        "link STT_FILE inventory",
    )
    result = {}
    for member, (index, item) in zip(members, inputs, strict=True):
        src = Path(member.removeprefix("src/lib/"))
        path = str(src.parent / ".libs" / f"libcares_la-{src.stem}.o")
        data = objects[item["sha256"]]
        obj = elf(data, "ET_REL")
        syms = list(obj.get_section_by_name(".symtab").iter_symbols())
        names = [s.name for s in syms if s["st_info"]["type"] == "STT_FILE"]
        require(
            item["path"] == path
            and linked["args"].count(path) == 1
            and not item["response_file"]
            and len(data) == item["size"]
            and names == [src.name],
            f"release object {path}",
        )
        result[member] = {
            "input_index": index,
            "path": path,
            "sha256": item["sha256"],
            "stt_file": names[0],
            "source_sha256": sha(files[member]),
            "defined_functions": sorted(
                s.name
                for s in syms
                if s["st_info"]["type"] == "STT_FUNC" and s["st_shndx"] != "SHN_UNDEF"
            ),
        }
    for member, name in [
        ("ares_sortaddrinfo.c", "ares_sortaddrinfo"),
        ("inet_ntop.c", "ares_inet_ntop"),
        ("inet_net_pton.c", "ares_inet_pton"),
        ("util/ares_math.c", "ares_count_bits_u8"),
    ]:
        require(
            name in result["src/lib/" + member]["defined_functions"]
            and any(s.name == name and s["st_size"] > 0 for s in symbols),
            name,
        )
    require(not result["src/lib/ares_sysconfig_mac.c"]["defined_functions"], "macOS code")
    return result
