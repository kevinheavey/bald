"""Inspect the pilot base and the separate libpsl release target as data only."""

import bz2
import hashlib
import io
import re
import tarfile
from pathlib import Path

import base_evidence
import zstandard
from base_evidence import require, sha
from elftools.elf.elffile import ELFFile
from owner_paths import Base, contents
from psl_sources import CP, CPV, DIST, DOCS, EBUILD, PF, UPSTREAM, manifest_entry
from review_notices import decode, unique
from validate import PINS, ROOT_LINKS

VDB = "var/db/pkg/" + CPV
LIB = "/usr/lib64/libpsl.so"
SONAME = "libpsl.so.5"
REAL = LIB + ".5.3.8"
TOOL = "/usr/bin/psl"
LINKS = {LIB: SONAME, LIB + ".5": Path(REAL).name}
SHARED = "51100068c02b613da4f5ecb5a47b42de8b857914b418d9ae1c995a4ef5d9dd7f"
ENV_FIELDS = (
    "SLOT",
    "EAPI",
    "CHOST",
    "USE",
    "IUSE",
    "KEYWORDS",
    "LICENSE",
    "RESTRICT",
    "CFLAGS",
    "CXXFLAGS",
    "LDFLAGS",
    "INHERITED",
)
# collect.py records these VDB fields on this base.
BUILD = ("BUILD_ID", "BINPKGMD5", "BUILD_TIME", "repository", *ENV_FIELDS)
EXTRA = (
    "CATEGORY",
    "PF",
    "REPO_REVISIONS",
    "DEPEND",
    "RDEPEND",
    "BDEPEND",
    "PROVIDES",
    "NEEDED.ELF.2",
)


def base_files(path, aliases, shared):
    with tarfile.open(path, "r:") as tar:
        base = Base(tar)

        def read(name):
            entry = base.members[name]
            require(entry.isfile() and entry.size <= 1 << 20, f"bad base member {name}")
            return tar.extractfile(entry).read()

        for link in ROOT_LINKS:
            entry = base.members[link["link"]]
            require(entry.issym() and entry.linkname == link["target"], "pilot root links")
        raw = {
            n: read(f"/{VDB}/{n}") for n in (*BUILD, *EXTRA, "CONTENTS", EBUILD, "environment.bz2")
        }
        image = {}
        for claim in contents(CPV, raw["CONTENTS"]):
            name = claim["path"]
            require(base.claims[name] == [claim], f"ambiguous installed owner: {name}")
            entry = base.members[name]
            image[name] = entry.linkname if entry.issym() else read(name)
        require(image[REAL] == shared, "shared input differs from base library")
        for name, item in aliases.items():
            observation = base.inspect(name, item=dict(item, real=item["real_path"]))
            require(
                observation["owner"] == CPV and observation["real"] == REAL,
                f"unverified base alias {name}: {observation['issues']}",
            )
        keys = [CP + "/" + n for n in (EBUILD, "Manifest", "metadata.xml")]
        keys.extend(f"eclass/{ec}.eclass" for ec in raw["INHERITED"].decode().split())
        repo = {k: read("/var/db/repos/gentoo/" + k) for k in keys}
        return raw, image, repo


def unpack(data, prefix):
    files = {}
    with tarfile.open(fileobj=io.BytesIO(data), mode="r:") as tar:
        for m in tar:
            if m.isdir():
                continue
            name = m.name.removeprefix(prefix)
            require(
                m.name.startswith(prefix)
                and name not in files
                and not name.startswith("/")
                and ".." not in Path(name).parts,
                f"bad package path {m.name}",
            )
            if prefix == "image/" and m.issym():
                files[name] = m.linkname
            else:
                require(m.isfile() and m.size < 1 << 20, f"bad package member {m.name}")
                files[name] = tar.extractfile(m).read()
    return files


def target_files(blob):
    outer = unpack(blob, PF + "/")
    manifest = outer.pop("Manifest")
    require(
        outer.keys() == {"gpkg-1", "metadata.tar.zst", "image.tar.zst"} and not outer["gpkg-1"],
        "wrong target package",
    )
    for name, data in outer.items():
        manifest_entry(manifest, "DATA", name, data)

    def inner(name):
        raw = zstandard.ZstdDecompressor().decompress(
            outer[name + ".tar.zst"], max_output_size=1 << 20, allow_extra_data=False
        )
        return unpack(raw, name + "/")

    return inner("metadata"), {"/" + k: v for k, v in inner("image").items()}


def recipe(raw, pinned, archive):
    # Re-run the existing installed-recipe extractor using the exact earlier row.
    keys = [*pinned["flags"], EBUILD, "environment.bz2"]
    vdb = {VDB + "/" + k: raw[k] for k in keys}
    # base_evidence returns RESTRICT separately even when the VDB supplies it.
    flags = pinned["flags"].copy()
    expected = flags.pop("RESTRICT")
    row, restrict = base_evidence.recipe(CPV, vdb, dict(pinned, flags=flags), {})
    require(
        restrict == expected == "test"
        and row["archives"] == [{k: archive[k] for k in ("file", "url", "sha256")}],
        "public recipe archive or restriction mismatch",
    )
    return dict(row, flags=pinned["flags"], archives=[archive])


def metadata(raw, package, ebuild, base):
    fields = {k: raw[k].decode().strip() for k in (*BUILD, *EXTRA) if k in raw}
    require(
        fields["CATEGORY"] + "/" + fields["PF"] == CPV
        and fields["EAPI"] == "8"
        and fields["repository"] == "gentoo"
        and fields["CHOST"] == "x86_64-pc-linux-gnu"
        and decode(fields["REPO_REVISIONS"]) == ({} if base else {"gentoo": PINS["tree"]})
        and raw[EBUILD] == ebuild,
        "installed package identity or ebuild",
    )
    for key in ("LICENSE", "USE", "IUSE", "SLOT", "RESTRICT", "CFLAGS", "CXXFLAGS", "LDFLAGS"):
        require(fields[key] == package[key.lower()], f"installed {key} mismatch")
    env = raw["environment.bz2"]
    saved = bz2.decompress(env)
    declarations = {k: fields[k] for k in (*ENV_FIELDS, "CATEGORY", "PF")}
    declarations.update(A=DIST, SRC_URI=UPSTREAM + DIST)
    for name, value in declarations.items():
        assignments = re.findall(rb"^declare (?:-x )?" + name.encode() + rb"=(.*)$", saved, re.M)
        literal = (" " if name == "INHERITED" else "") + value
        require(assignments == [b'"' + literal.encode() + b'"'], f"saved {name} mismatch")
    return dict(
        fields=fields,
        saved_archive=DIST,
        saved_src_uri=UPSTREAM + DIST,
        ebuild_sha256=sha(ebuild),
        build_environment_sha256=sha(env),
        contents_sha256=sha(raw["CONTENTS"]),
    )


def check_files(raw, image, original):
    claims = unique((c["path"], c) for c in contents(CPV, raw["CONTENTS"]))
    require(
        claims.keys() == image.keys() and image.items() >= LINKS.items(), "image paths or links"
    )
    for path, claim in claims.items():
        data = image[path]
        if path in LINKS:
            require(data == claim.get("target"), f"CONTENTS link {path}")
        else:
            require(
                isinstance(data, bytes)
                and hashlib.md5(data, usedforsecurity=False).hexdigest() == claim.get("md5"),
                f"CONTENTS object {path}",
            )
    for path, source in (
        ("/usr/include/libpsl.h", "include/libpsl.h"),
        ("/usr/bin/psl-make-dafsa", "src/psl-make-dafsa"),
    ):
        require(image[path] == original[source], f"installed {path}")
    for name in DOCS:
        require(bz2.decompress(image[f"/usr/share/doc/{PF}/{name}.bz2"]) == original[name], name)
    man = "/usr/share/man/man1/"
    require(
        bz2.decompress(image[man + "psl-make-dafsa.1.bz2"]) == original["src/psl-make-dafsa.1"]
        and bz2.decompress(image[man + "psl.1.bz2"])
        == original["tools/psl.1"].replace(b"August 2026", b"December 2026", 1),
        "man pages",
    )
    pc = image["/usr/lib64/pkgconfig/libpsl.pc"]
    require(
        b"Version: 0.23.3\n" in pc
        and b"Requires.private: libidn2\n" in pc
        and b"Libs.private: -lunistring\n" in pc,
        "pkg-config mismatch",
    )
    return {path: claim["line"] for path, claim in claims.items()}


def suffix_match(data, suffixes):
    table, identifier = suffixes
    tag = identifier.encode() + b"\0"
    require(data.count(table) == 1 and data.count(tag) == 1, "embedded suffix data mismatch")
    return dict(table_offset=data.index(table), identifier_offset=data.index(tag))


def elf_image(path, data, fields, original, suffixes):
    elf = ELFFile(io.BytesIO(data))
    tool = path == TOOL
    require(
        elf["e_machine"] == "EM_X86_64"
        and elf["e_type"] == "ET_DYN"
        and any(elf.iter_segments(type="PT_INTERP")) == tool,
        f"wrong ELF role: {path}",
    )
    dynamic = elf.get_section_by_name(".dynamic")
    names = [t.soname for t in dynamic.iter_tags("DT_SONAME")]
    needed = [t.needed for t in dynamic.iter_tags("DT_NEEDED")]
    soname = "" if tool else SONAME
    line = f"X86_64;{path};{soname};;{','.join(needed)};x86_64"
    require(
        names == ([] if tool else [SONAME])
        and needed
        == ([SONAME, "libc.so.6"] if tool else ["libidn2.so.0", "libunistring.so.5", "libc.so.6"])
        and line in fields["NEEDED.ELF.2"].splitlines()
        and fields["PROVIDES"] == "x86_64: " + SONAME,
        "ELF dependency mismatch",
    )
    (build_id,) = [
        note["n_desc"]
        for section in elf.iter_sections(type="SHT_NOTE")
        for note in section.iter_notes()
        if note["n_type"] == "NT_GNU_BUILD_ID"
    ]
    result = dict(
        path=path,
        sha256=sha(data),
        size=len(data),
        build_id=build_id,
        soname=soname,
        needed=needed,
        interpreter=tool,
        sections={k: sha(elf.get_section_by_name(k).data()) for k in (".text", ".rodata")},
    )
    if not tool:
        dynsym = elf.get_section_by_name(".dynsym")
        imports = sorted(
            s.name
            for s in dynsym.iter_symbols()
            if s["st_shndx"] == "SHN_UNDEF" and s.name.startswith("idn2_")
        )
        require(imports, "missing libidn2 imports")
        api = sorted(re.findall(r"^\s+(psl_\w+)\(", original["include/libpsl.h"].decode(), re.M))
        exports = sorted(
            s.name
            for s in dynsym.iter_symbols()
            if s["st_info"]["type"] == "STT_FUNC" and s["st_shndx"] != "SHN_UNDEF"
        )
        require(exports == api and len(api) == 22, "library API mismatch")
        result.update(
            exports=exports, idn2_imports=imports, suffix_data=suffix_match(data, suffixes)
        )
    return result


def installation(raw, image, original, suffixes, package, ebuild, base):
    result = metadata(raw, package, ebuild, base)
    result["contents_lines"] = check_files(raw, image, original)
    result["elf"] = {
        p: elf_image(p, image[p], result["fields"], original, suffixes) for p in (REAL, TOOL)
    }
    return result


def release_units(links, blobs, target, original, suffixes):
    """Join Meson inputs to relocatables and the library reused in the psl link."""
    library = "src/" + Path(REAL).name
    sources = {
        library + ".p/psl.c.o": ("src/psl.c", "psl_builtin"),
        library + ".p/lookup_string_in_fixed_set.c.o": (
            "src/lookup_string_in_fixed_set.c",
            "LookupStringInFixedSet",
        ),
        "tools/psl.p/psl.c.o": ("tools/psl.c", "main"),
    }
    local = {}
    for path, row in links.items():
        inputs = unique((i["path"], i) for i in row["inputs"] if not i["owner"])
        expected = {n for n in sources if n.startswith("src/" if path == REAL else "tools/")}
        if path == TOOL:
            expected.add(library)
        require(
            inputs.keys() == expected and not local.keys() & expected, "unexpected target inputs"
        )
        for name, item in inputs.items():
            data = blobs[item["sha256"]]
            require(
                item["size"] == len(data)
                and not item["response_file"]
                and not item["real_path"]
                and decode(item["symlinks"]) == [],
                name,
            )
            local[name] = data
    result = {}
    for name, (member, symbol) in sources.items():
        data = local[name]
        elf = ELFFile(io.BytesIO(data))
        symbols = list(elf.get_section_by_name(".symtab").iter_symbols())
        require(
            elf["e_type"] == "ET_REL"
            and elf["e_machine"] == "EM_X86_64"
            and [s.name for s in symbols if s["st_info"]["type"] == "STT_FILE"]
            == [Path(member).name]
            and any(s.name == symbol and s["st_size"] > 0 for s in symbols),
            f"unexpected compilation unit {name}",
        )
        result[name] = dict(member=PF + "/" + member, sha256=sha(data), symbol=symbol)
        if member == "src/psl.c":
            result[name]["suffix_data"] = suffix_match(data, suffixes)
    linked = elf_image(REAL, local[library], target["fields"], original, suffixes)
    installed = target["elf"][REAL]
    require(
        linked["sha256"] == links[REAL]["output_sha256"]
        and linked["size"] == links[REAL]["output_size"]
        and linked["sections"] == installed["sections"]
        and linked["build_id"] == installed["build_id"],
        "release library output differs from psl input or installed code",
    )
    return {"units": result, "library_input_to_tool": linked}
