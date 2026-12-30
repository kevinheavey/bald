"""Verify the shared base and the separate release target, without loading either ELF."""

import bz2
import hashlib
import io
import re
import tarfile
from pathlib import PurePosixPath

import owner_paths
import validate
import zstandard
from base_evidence import require, sha, verify
from elftools.elf.elffile import ELFFile
from zlib_sources import ARCHIVE, DOCUMENTS, PATCHES, PF, ZLIB, pic_objects

LIB = "/usr/lib64/libz.so.1.4"
SONAME = "libz.so.1"
LINKS = ["/usr/lib64/libz.so", "/usr/lib64/" + SONAME]
BUILD = (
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
VDB_ONLY = ("BUILD_ID", "BINPKGMD5")
SLICES = {
    "00007": (
        130757120,
        "2e92b89d2ee07377a823f8bf1e84f9d4efb5a7c0fc3430714ba41e2fcadb4cab",
    ),
    "00058": (
        8486912,
        "d2e6daf7690ec37dfd1e9c1702a8aea5f4119e725c737a9dfaaa9e7cbfa9b2f1",
    ),
    "00194": (
        121609216,
        "daa5cbdea2f4ba3d8985f8a04dd43dc9562c8cc74d25d0f8727ee04d5d762fa5",
    ),
}


def slices(cache):
    result = {}
    for number, (start, expected) in SLICES.items():
        path = cache / f"{number}.slice"
        verify(path, expected)
        result[f"data/pack-{number}.tar"] = start, path.read_bytes()
    return result


def unpack(row, packs):
    start, data = packs[row["pack"]]
    offset = row["offset"] - start
    size = row["stored_size"]
    stop = offset + size
    padded = stop + (-size % 512)
    require(
        512 <= offset < stop <= padded <= len(data) and not offset % 512, "pack range"
    )
    member = tarfile.TarInfo.frombuf(data[offset - 512 : offset], "utf8", "strict")
    require(
        member.isfile()
        and member.name == row["sha256"] + ".zst"
        and member.size == size
        and not any(data[stop:padded]),
        "pack member",
    )
    raw = validate.decode_member(data[offset:stop], row["size"])
    require(len(raw) == row["size"] and sha(raw) == row["sha256"], "raw object")
    return raw


def binary_package(data):
    """Read the two nested GPKG tars only after checking the outer object's digest."""
    with tarfile.open(fileobj=io.BytesIO(data), mode="r:") as archive:
        parts = validate.unique(
            (m.name, archive.extractfile(m).read()) for m in archive if m.isfile()
        )
    manifest = parts.pop(f"{PF}/Manifest")
    expected = {f"{PF}/gpkg-1", f"{PF}/metadata.tar.zst", f"{PF}/image.tar.zst"}
    require(parts.keys() == expected, "GPKG components")
    for line in manifest.decode().splitlines():
        kind, name, size, *rest = line.split()
        blob = parts[f"{PF}/{name}"]
        expected.remove(f"{PF}/{name}")
        hashes = dict(zip(rest[::2], rest[1::2], strict=True))
        require(
            kind == "DATA"
            and len(blob) == int(size)
            and hashlib.sha512(blob).hexdigest() == hashes["SHA512"]
            and hashlib.blake2b(blob).hexdigest() == hashes["BLAKE2B"],
            "GPKG Manifest",
        )
    require(not expected, "incomplete GPKG Manifest")

    def contents(prefix):
        decoder = zstandard.ZstdDecompressor().decompressobj()
        raw = decoder.decompress(parts[f"{PF}/{prefix}.tar.zst"])
        require(decoder.eof and not decoder.unused_data, f"GPKG frame {prefix}")
        with tarfile.open(fileobj=io.BytesIO(raw), mode="r:") as archive:
            return validate.unique(
                (
                    m.name.removeprefix(prefix + "/"),
                    archive.extractfile(m).read() if m.isfile() else m.linkname,
                )
                for m in archive
                if not m.isdir()
            )

    return contents("metadata"), contents("image")


def build_info(meta, recipe, is_base):
    fields = BUILD + VDB_ONLY if is_base else BUILD
    flags = {k: meta[k].decode().strip() for k in fields}
    env = meta["environment.bz2"]
    saved = bz2.decompress(env)
    require("RESTRICT" not in meta, "unexpected VDB RESTRICT")
    for key, value in dict(
        flags, PF=PF, CATEGORY="sys-libs", RESTRICT="", A=ARCHIVE
    ).items():
        if key in (*VDB_ONLY, "BUILD_TIME", "repository"):
            continue
        hits = re.findall(
            rb"^declare (?:-x )?" + key.encode() + rb'="([^"]*)"$', saved, re.MULTILINE
        )
        require([v.decode().strip() for v in hits] == [value], f"saved {key}")
    patches = " ".join(
        f'[{i}]="/var/tmp/portage/{ZLIB}/files/{name}"'
        for i, name in enumerate(PATCHES)
    )
    require(
        re.findall(rb"^declare -a PATCHES=(.*)$", saved, re.MULTILINE)
        == [f"({patches})".encode()],
        "saved PATCHES",
    )
    require(
        sha(meta[PF + ".ebuild"]) == recipe["ebuild_sha256"]
        and meta["PROVIDES"].strip() == b"x86_64: libz.so.1"
        and meta["NEEDED.ELF.2"].decode().strip()
        == f"X86_64;{LIB};{SONAME};;libc.so.6;x86_64",
        "installed recipe or SONAME",
    )
    if is_base:
        require(
            sha(env) == recipe["build_environment_sha256"]
            and all(flags[k] == v for k, v in recipe["flags"].items()),
            "base flags",
        )
    else:
        require(
            meta["CATEGORY"].strip() == b"sys-libs"
            and meta["PF"].decode().strip() == PF,
            "GPKG package",
        )
    return {
        "flags": flags,
        "saved_restrict": "",
        "installed_restrict": None,
        "repo_revisions": validate.parse(meta["REPO_REVISIONS"]),
        "contents_sha256": sha(meta["CONTENTS"]),
        "ebuild_sha256": recipe["ebuild_sha256"],
        "build_environment_sha256": sha(env),
    }


def library(data, files, path=LIB):
    elf = ELFFile(io.BytesIO(data))
    tags = elf.get_section_by_name(".dynamic")
    [build] = elf.get_section_by_name(".note.gnu.build-id").iter_notes()
    require(
        elf["e_type"] == "ET_DYN"
        and elf["e_machine"] == "EM_X86_64"
        and [t.soname for t in tags.iter_tags("DT_SONAME")] == [SONAME]
        and [t.needed for t in tags.iter_tags("DT_NEEDED")] == ["libc.so.6"],
        "libz ELF",
    )
    strings = []
    for source in ("deflate.c", "inftrees.c"):
        [text] = re.findall(rb'_copyright\[\] =\s*"([^"]+)"', files[source])
        require(text + b"\0" in data, f"missing embedded copyright {source}")
        strings.append(text.decode())
    return {
        "path": path,
        "sha256": sha(data),
        "size": len(data),
        "build_id": build["n_desc"],
        "soname": SONAME,
        "needed": ["libc.so.6"],
        "credits": strings,
    }


def image_info(meta, image, recipe, files, is_base):
    info = build_info(meta, recipe, is_base)
    claims = validate.unique(
        (c["path"], c) for c in owner_paths.contents(ZLIB, meta["CONTENTS"])
    )
    for path, claim in claims.items():
        data = image[path.lstrip("/")]
        if claim["kind"] == "sym":
            require(
                path in LINKS and data == claim["target"] == "libz.so.1.4",
                f"link {path}",
            )
        else:
            require(
                hashlib.md5(data, usedforsecurity=False).hexdigest() == claim["md5"],
                f"CONTENTS {path}",
            )
    require(
        set(LINKS + [LIB]) <= claims.keys()
        and not any(p.endswith("/libz.a") or "/libminizip" in p for p in claims),
        "library set",
    )
    info["library"] = library(image[LIB.lstrip("/")], files)
    info["claims"] = [claims[p] for p in [*LINKS, LIB]]
    # configure substitutes these two #if lines. Retain the unmodified source
    # credit in the notice stage and compare both actual installed headers.
    conf = files["zconf.h.in"]
    for macro in (b"UNISTD", b"STDARG"):
        conf = conf.replace(
            b"#if HAVE_" + macro + b"_H-0     /* may be", b"#if 1     /* was"
        )
    require(
        conf == image["usr/include/zconf.h"]
        and files["zlib.h"] == image["usr/include/zlib.h"],
        "installed headers",
    )
    info["headers"] = {"zconf.h": sha(conf), "zlib.h": sha(files["zlib.h"])}
    pc = files["zlib.pc.in"]
    for k, v in {
        "prefix": "/usr",
        "exec_prefix": "${prefix}",
        "libdir": "/usr/lib64",
        "sharedlibdir": "${libdir}",
        "includedir": "${prefix}/include",
        "VERSION": "1.4",
    }.items():
        pc = pc.replace(f"@{k}@".encode(), v.encode())
    require(pc == image["usr/lib64/pkgconfig/zlib.pc"], "installed pkg-config metadata")
    info["pkgconfig_sha256"] = sha(pc)
    info["documentation"] = {}
    for name in DOCUMENTS:
        folder = "man/man3" if name == "zlib.3" else f"doc/{PF}"
        path = f"usr/share/{folder}/{PurePosixPath(name).name}.bz2"
        require(bz2.decompress(image[path]) == files[name], f"installed {name}")
        info["documentation"][name] = "/" + path
    return info


def installed(archive, recipe, files, raw, aliases):
    # owner_paths indexes all VDB claims, including routes through merged /usr.
    with tarfile.open(archive, "r:") as tar:
        base = owner_paths.Base(tar)
        prefix = "/" + recipe["location"] + "/"
        names = {
            *BUILD,
            *VDB_ONLY,
            "RESTRICT",
            "environment.bz2",
            "CONTENTS",
            PF + ".ebuild",
            "REPO_REVISIONS",
            "PROVIDES",
            "NEEDED.ELF.2",
        }
        meta = {
            k: tar.extractfile(base.members[prefix + k]).read()
            for k in names
            if prefix + k in base.members
        }
        image = {}
        for claim in owner_paths.contents(ZLIB, meta["CONTENTS"]):
            member = base.members[claim["path"]]
            require(member.isfile() or member.issym(), "unexpected base member")
            image[claim["path"].lstrip("/")] = (
                tar.extractfile(member).read() if member.isfile() else member.linkname
            )
        require(image[LIB.lstrip("/")] == raw, "base vs release input bytes")
        info = image_info(meta, image, recipe, files, True)
        for alias in aliases:
            probe = base.inspect(
                alias["path"],
                item=dict(alias, real=LIB, size=len(raw), sha256=sha(raw)),
            )
            alias["issues"] = probe["issues"]
            if alias["issues"]:
                # Two old release paths traverse a GCC 15 directory absent here.
                require(
                    alias["path"].startswith("/usr/lib/gcc/x86_64-pc-linux-gnu/15/")
                    and not alias["debug_count"],
                    "unproven installed alias",
                )
                continue
            require(
                probe["owner"] == ZLIB
                and probe["real"] == LIB
                and probe["claims"] == info["claims"][-1:],
                "wrong installed owner",
            )
            for link in alias["symlinks"]:
                if link["link"] in LINKS:
                    require(
                        [c["cpv"] for c in probe["link_claims"][link["link"]]]
                        == [ZLIB],
                        "link owner",
                    )
        return info


def link_objects(row, objects, packs, files, debug=False):
    """Tie the recorded library link to the upstream .map and PIC source names."""
    names = pic_objects(files["Makefile.in"])
    script = f"/var/tmp/portage/{ZLIB}/work/{PF}/zlib.map"
    args = row["args"]
    require(
        [arg for arg in args if arg.endswith(".lo")] == names
        and args[args.index("-soname") + 1] == SONAME
        and args[args.index("--version-script") + 1] == script,
        "link operands",
    )
    result = {}
    for item in row["inputs"]:
        name = PurePosixPath(item["path"]).name
        if name not in [*names, "zlib.map"]:
            continue
        obj = objects[item["sha256"]]
        require(
            name not in result
            and item["size"] == obj["size"]
            and not item["response_file"]
            and item["path"] == (script if name == "zlib.map" else name)
            and item["owner"] == (ZLIB if debug else ""),
            f"link input {name}",
        )
        data = unpack(obj, packs)
        if name == "zlib.map":
            require(data == files[name], "version script")
        else:
            elf = ELFFile(io.BytesIO(data))
            source = name.removesuffix(".lo") + ".c"
            entries = elf.get_section_by_name(".symtab").iter_symbols()
            require(
                elf["e_type"] == "ET_REL"
                and elf["e_machine"] == "EM_X86_64"
                and [s.name for s in entries if s["st_info"]["type"] == "STT_FILE"]
                == [source]
                and source in files,
                f"source filename {name}",
            )
            if debug:
                [unit] = elf.get_dwarf_info().iter_CUs()
                attrs = unit.get_top_DIE().attributes
                producer = attrs["DW_AT_producer"].value.split()
                require(
                    attrs["DW_AT_name"].value.decode()
                    == f"/var/tmp/portage/{ZLIB}/work/{PF}/{source}"
                    and b"-O0" in producer
                    and b"-g" in producer,
                    f"DWARF {name}",
                )
        result[name] = obj["sha256"]
    require(set(result) == {*names, "zlib.map"}, "missing objects or version script")
    return result


def allocated(data):
    """Compare loaded section addresses, flags and bytes despite differing ELF file digests."""
    elf = ELFFile(io.BytesIO(data))
    return validate.unique(
        (
            section.name,
            (
                section["sh_size"],
                section["sh_addr"],
                section["sh_flags"],
                sha(section.data()),
            ),
        )
        for section in elf.iter_sections()
        if section["sh_flags"] & 2  # SHF_ALLOC
    )


def build_uses(rows, link, objects, packs, files, image=None):
    """The two shared examples make the pre-install library output available as input bytes."""
    results, static = {}, set()
    debug = image is None
    for suffix, test in [("", "teststatic"), ("sh", "testshared"), ("64", "test64")]:
        require(f"\n{test}:".encode() in files["Makefile.in"], f"missing {test}")
        for prefix in ("example", "minigzip"):
            name = prefix + suffix
            [row] = [r for r in rows if r["output"] == name]
            [item] = [
                i for i in row["inputs"] if i["path"] in ("libz.a", link["output"])
            ]
            digest = item["sha256"]
            require(
                row["cwd"] == link["cwd"]
                and row["exit"] == 0
                and not item["response_file"]
                and item["owner"] == (ZLIB if debug else "")
                and f"./{name} ".encode() in files["Makefile.in"],
                f"test program {name}",
            )
            if suffix == "sh":
                require(
                    item["path"] == link["output"]
                    and digest == link["output_sha256"]
                    and item["size"] == link["output_size"],
                    f"shared test {name}",
                )
            else:
                require(
                    item["path"] == "libz.a"
                    and item["size"] == objects[digest]["size"],
                    f"static test {name}",
                )
                static.add(digest)
            results[name] = {
                "case_id": row["case_id"],
                "role": row["role"],
                "input": item["path"],
                "make_target": test,
            }
    [archive] = static
    require(unpack(objects[archive], packs).startswith(b"!<arch>\n"), "build archive")
    data = unpack(objects[link["output_sha256"]], packs)
    info = library(data, files, link["output"])
    require(
        info["size"] == link["output_size"]
        and info["build_id"] == link["output_build_id"],
        "captured DSO",
    )
    if image is not None:
        sections = allocated(data)
        require(
            sections and sections == allocated(image[LIB.lstrip("/")]),
            "installed ELF sections",
        )
        info["matching_allocated_sections"] = len(sections)
    return {"programs": results, "static_sha256": archive, "shared": info}
