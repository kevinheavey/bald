"""Compare the pilot VDB, release target GPKG and upstream libmnl interfaces."""

import bz2
import hashlib
import io
import re
import tarfile
from pathlib import Path

import zstandard
from elftools.elf.elffile import ELFFile
from mnl_sources import (
    CPV,
    DIST,
    EBUILD,
    ECLASSES,
    HEADER,
    PACKAGE,
    PF,
    SCRIPT,
    UNITS,
    base_evidence,
    parse,
    require,
    sha,
    unique,
    validate,
)
from owner_paths import Base, contents

VDB = "var/db/pkg/" + CPV
SONAME = "libmnl.so.0"
REAL = "/usr/lib64/libmnl.so.0.2.0"
LINKS = ("/usr/lib64/libmnl.so", "/usr/lib64/" + SONAME)
SHARED = "fb1906559050a625108acd38de113377fb10934c9fef0be0bfb6febab4d6f6a2"
FIELDS = (
    "CATEGORY",
    "PF",
    "CHOST",
    "EAPI",
    "INHERITED",
    "KEYWORDS",
    "CFLAGS",
    "CXXFLAGS",
    "LDFLAGS",
    "IUSE",
    "USE",
    "LICENSE",
    "SLOT",
)
EXTRA = ("BUILD_TIME", "repository", "NEEDED.ELF.2", "PROVIDES")
IDENTITY = ("BUILD_ID", "BINPKGMD5")
RANGES = {
    "shared": (
        "data/pack-00009.tar",
        18123776,
        "4a3b2a786c5395f80ec227ee06682edf347ad3369e5fb9b256b9537ffcf0c8bb",
    ),
    "target": (
        "data/pack-00147.tar",
        337885696,
        "077307beb99dbb7818401e39dcc6d5af33b96a3fb69e9ba4c1f4bc305cf477b2",
    ),
}


def member(archive, entry, row, start=0):
    require(
        entry.isfile()
        and entry.name == row["sha256"] + ".zst"
        and entry.offset_data + start == row["offset"]
        and entry.size == row["stored_size"],
        "pack member coordinates",
    )
    data = validate.decode_member(archive.extractfile(entry).read(), row["size"])
    require(len(data) == row["size"] and sha(data) == row["sha256"], "wrong object bytes")
    return data


def ranges(root, objects):
    blobs = {}
    for name, (pack, start, digest) in RANGES.items():
        path = root / f"data/{name}.range"
        base_evidence.verify(path, digest)
        with tarfile.open(path, "r:") as archive:
            for entry in archive:
                key = entry.name.removesuffix(".zst")
                row = objects[key]
                require(key not in blobs and row["pack"] == pack, "unexpected pack member")
                require(row["shared"] is (key == SHARED), "wrong sharing status")
                blobs[key] = member(archive, entry, row, start)
    require(blobs.keys() == objects.keys(), "missing pack member")
    return blobs


def unpack(blob, prefix, wanted=None):
    result = {}
    with tarfile.open(fileobj=io.BytesIO(blob), mode="r:") as archive:
        for entry in archive:
            if entry.isdir():
                continue
            name = entry.name.removeprefix(prefix)
            if wanted is not None and "/" + name not in wanted:
                continue
            require(entry.name.startswith(prefix) and name not in result, "invalid GPKG member")
            if entry.issym() and prefix == "image/":
                result[name] = entry.linkname
            else:
                require(entry.isfile() and entry.size <= 32 << 20, "expected bounded regular file")
                result[name] = archive.extractfile(entry).read()
    return result


def gpkg(data, pf=PF, wanted=None):
    files = unpack(data, pf + "/")
    manifest = files.pop("Manifest").decode()
    require(files.keys() == {"metadata.tar.zst", "image.tar.zst", "gpkg-1"}, "GPKG contents")
    # The order of SHA512 and BLAKE2B differs between the two GPKGs.
    remaining = files.copy()
    for line in manifest.splitlines():
        kind, name, size, a, x, b, y = line.split()
        blob = remaining.pop(name)
        require(
            kind == "DATA"
            and size == str(len(blob))
            and {a: x, b: y}
            == {
                "BLAKE2B": hashlib.blake2b(blob).hexdigest(),
                "SHA512": hashlib.sha512(blob).hexdigest(),
            },
            "GPKG Manifest mismatch",
        )
    require(not remaining, "incomplete GPKG Manifest")

    def inner(name, paths=None):
        raw = zstandard.ZstdDecompressor().decompress(
            files[name + ".tar.zst"], max_output_size=32 << 20, allow_extra_data=False
        )
        return unpack(raw, name + "/", paths)

    return inner("metadata"), {"/" + k: v for k, v in inner("image", wanted).items()}


def declarations(saved, flags):
    # Only compare literal lines. Never source an installed environment.
    for key, value in flags.items():
        matches = re.findall(rb"^declare (?:-x )?" + key.encode() + rb"=(.*)$", saved, re.MULTILINE)
        prefix = " " if key == "INHERITED" else ""
        require(matches == [f'"{prefix}{value}"'.encode()], f"saved {key}")
    uri = f"https://www.netfilter.org/projects/libmnl/files/{DIST}"
    require(
        re.findall(rb"^declare SRC_URI=.*$", saved, re.MULTILINE)
        == [rf"declare SRC_URI=$'{uri}\n\tverify-sig? ( {uri}.sig )'".encode()],
        "unexpected saved SRC_URI",
    )


def metadata(raw, package, base):
    fields = (*FIELDS, *EXTRA, *(IDENTITY if base else ("REPO_REVISIONS",)))
    flags = {k: raw[k].decode().strip() for k in fields}
    require(
        flags["CATEGORY"] + "/" + flags["PF"] == CPV
        and flags["repository"] == "gentoo"
        and flags["CHOST"] == "x86_64-pc-linux-gnu"
        and flags["EAPI"] == "8"
        and flags["INHERITED"] == ("verify-sig" if base else " ".join(ECLASSES))
        and "RESTRICT" not in raw
        and ("REPO_REVISIONS" in raw) is not base,
        "installed package identity",
    )
    if not base:
        require(parse(flags["REPO_REVISIONS"]) == {"gentoo": package["tree_commit"]}, "target tree")
    for key in ("CFLAGS", "CXXFLAGS", "LDFLAGS", "USE", "IUSE", "LICENSE", "SLOT"):
        require(flags[key] == package[key.lower()], f"package {key}")
    env = raw["environment.bz2"]
    saved = {"A": DIST, "RESTRICT": ""}
    declarations(bz2.decompress(env), {k: flags[k] for k in FIELDS} | saved)
    return {
        "flags": flags,
        "saved": saved,
        "restrict_file": False,
        "contents_sha256": sha(raw["CONTENTS"]),
        "build_environment_sha256": sha(env),
        "ebuild_sha256": sha(raw[EBUILD]),
    }


def base_files(root, aliases):
    with tarfile.open(root / "base.tar", "r:") as archive:
        base = Base(archive)

        def read(path):
            entry = base.members[path]
            require(entry.isfile() and entry.size <= 1 << 20, path)
            return archive.extractfile(entry).read()

        # Compare the repository on the runtime to the sources tree, separately from the VDB.
        for name in (
            PACKAGE + "Manifest",
            PACKAGE + EBUILD,
            PACKAGE + "metadata.xml",
            *(f"gentoo/eclass/{ec}.eclass" for ec in ECLASSES),
        ):
            require(read("/var/db/repos/" + name) == (root / "src" / name).read_bytes(), name)
        prefix = "/" + VDB + "/"
        raw = {path[len(prefix) :]: read(path) for path in base.members if path.startswith(prefix)}
        image = {}
        for claim in contents(CPV, raw["CONTENTS"]):
            path = claim["path"]
            require(base.claims[path] == [claim], f"ambiguous VDB ownership: {path}")
            entry = base.members[path]
            image[path] = entry.linkname if entry.issym() else read(path)
        for alias in aliases:
            item = dict(alias, sha256=SHARED, size=len(image[REAL]), real=REAL)
            observed = base.inspect(alias["path"], item=item)
            require(observed["owner"] == CPV and not observed["issues"], f"base alias: {observed}")
        return raw, image


def recipe(root, raw, source):
    # g20 predates mandatory sizes. Verify its fields, adding the indexed archive size.
    [row] = [r for r in parse((root / "g20/base-recipes.json").read_bytes()) if r["cpv"] == CPV]
    require(row.pop("source_archive_count") == 1, "archive count")
    [download] = row["archives"]
    require("size" not in download, "unexpected archive fields")
    download["size"] = source["size"]
    entry = {
        "file": DIST,
        "size": source["size"],
        "url": base_evidence.URL + source["file"],
        "sha256": source["sha256"],
    }
    vdb = {VDB + "/" + name: raw[name] for name in (*row["flags"], "environment.bz2", EBUILD)}
    result, restrict = base_evidence.recipe(CPV, vdb, row, {DIST: entry})
    require(restrict == "", "base restriction")
    return result


def image_checks(raw, image, source):
    claims = unique((c["path"], c) for c in contents(CPV, raw["CONTENTS"]))
    doc = f"/usr/share/doc/{PF}/README.bz2"
    pc = "/usr/lib64/pkgconfig/libmnl.pc"
    header = "/usr/" + HEADER
    require(image.keys() == claims.keys() == {REAL, *LINKS, header, pc, doc}, "installed paths")
    for path, blob in image.items():
        if path in LINKS:
            require(claims[path].get("target") == blob == Path(REAL).name, "installed link")
        else:
            md5 = hashlib.md5(blob, usedforsecurity=False).hexdigest()
            require(claims[path].get("md5") == md5, f"CONTENTS mismatch: {path}")
    require(bz2.decompress(image[doc]) == source["README"], "installed README")
    require(image[header] == source[HEADER], "installed header")
    expected = source["libmnl.pc.in"]
    for key, value in {
        "prefix": "/usr",
        "exec_prefix": "${prefix}",
        "libdir": "/usr/lib64",
        "includedir": "${prefix}/include",
        "VERSION": "1.0.5",
    }.items():
        expected = expected.replace(f"@{key}@".encode(), value.encode())
    require(image[pc] == expected, "pkg-config metadata")
    return list(claims.values())


def compare_ebuilds(installed, target, source):
    require(target == source, "target ebuild differs from sources")
    delta = []
    for number, (old, new) in enumerate(
        zip(installed.splitlines(True), target.splitlines(True), strict=True), 1
    ):
        if old != new:
            require(
                (number == 1 and old.replace(b"1999-2023", b"1999-2025") == new)
                or (
                    number == 16 and old.startswith(b'KEYWORDS="') and new.startswith(b'KEYWORDS="')
                ),
                "unexpected installed ebuild change",
            )
            delta.append(
                {"line": number, "installed": old.decode().strip(), "tree": new.decode().strip()}
            )
    require(len(delta) == 2, "unexpected ebuild delta")
    return delta


def version_map(script):
    groups = re.findall(rb"^(LIBMNL_\d\.\d) \{(.*?)^\}", script, re.DOTALL | re.MULTILINE)
    expected = unique(
        (name.decode(), version.decode())
        for version, block in groups
        for name in re.findall(rb"^  (mnl_\w+);$", block, re.MULTILINE)
    )
    require(len(expected) == 68 and len(groups) == 3, "unexpected version script")
    return expected


def functions(elf, table):
    for index, symbol in enumerate(elf.get_section_by_name(table).iter_symbols()):
        if (
            symbol["st_info"]["type"] == "STT_FUNC"
            and symbol["st_shndx"] != "SHN_UNDEF"
            and symbol["st_info"]["bind"] == "STB_GLOBAL"
        ):
            yield index, symbol.name


def build_ids(elf):
    return [
        note["n_desc"]
        for section in elf.iter_sections(type="SHT_NOTE")
        for note in section.iter_notes()
        if note["n_type"] == "NT_GNU_BUILD_ID"
    ]


def consumer_binary(raw, data, case, path, exports):
    """Check direct dependency retention in the installed release output."""
    cpv = case["cpv"]
    [claim] = [c for c in contents(cpv, raw["CONTENTS"]) if c["path"] == path]
    elf = ELFFile(io.BytesIO(data))
    needed = [t.needed for t in elf.get_section_by_name(".dynamic").iter_tags("DT_NEEDED")]
    lines = [line.split(";") for line in raw["NEEDED.ELF.2"].decode().splitlines()]
    [line] = [row for row in lines if row[1] == path]
    ids = build_ids(elf)
    require(
        hashlib.md5(data, usedforsecurity=False).hexdigest() == claim["md5"]
        and case["role"] == "shipped"
        and case["exit"] == 0
        and ids == [case["output_build_id"]]
        and ids[0]
        and elf["e_machine"] == "EM_X86_64"
        and line[0] == "X86_64"
        and ",".join(needed) == line[4],
        f"installed consumer metadata: {path}",
    )
    versions = unique(
        (v["vna_other"], v.name)
        for lib, aux in elf.get_section_by_name(".gnu.version_r").iter_versions()
        if lib.name == SONAME
        for v in aux
    )
    table = elf.get_section_by_name(".gnu.version")
    imports = {}
    for i, symbol in enumerate(elf.get_section_by_name(".dynsym").iter_symbols()):
        idx = table.get_symbol(i)["ndx"]
        if symbol.name.startswith("mnl_") or idx in versions:
            require(
                symbol["st_shndx"] == "SHN_UNDEF"
                and symbol.name not in imports
                and symbol["st_info"]["type"] == "STT_FUNC"
                and versions[idx] == exports[symbol.name]["version"],
                "libmnl import mismatch",
            )
            imports[symbol.name] = versions[idx]
    require(bool(imports) == bool(versions) == (SONAME in needed), f"dependency mismatch: {path}")
    return {
        "path": path,
        "sha256": sha(data),
        "size": len(data),
        "build_ids": ids,
        "needed": needed,
        "claim": claim,
        "imports": imports,
        "direct": SONAME in needed,
    }


def consumer_packages(root, groups, objects, exports):
    # Authenticate all 20 individual byte ranges, including header and padding,
    # before opening them. The release index separately pins every decoded GPKG.
    paths = {}
    for digest, obj in objects.items():
        [number] = re.findall(r"^data/pack-(\d{5})\.tar$", obj["pack"])
        paths[digest] = root / "data/consumers" / f"{number}-{obj['offset']}.range"
    sums = "".join(
        f"{sha(path.read_bytes())}  {path.relative_to(root).as_posix()}\n"
        for path in sorted(paths.values())
    )
    require(
        sha(sums.encode()) == "9fa04ccb392cdc170308970605443c18a1c0ea3719bb909cf88b5fbea7c84205",
        "consumer range SHA-256 mismatch",
    )
    binaries = {}
    for digest, entries in groups.items():
        obj = objects[digest]
        [cpv] = {case["cpv"] for case, _ in entries}
        with tarfile.open(paths[digest], "r:") as pack:
            [entry] = pack.getmembers()
            data = member(pack, entry, obj, obj["offset"] - 512)
        wanted = {path for _, path in entries}
        raw, image = gpkg(data, cpv.split("/")[1], wanted)
        require(
            raw["CATEGORY"].strip() + b"/" + raw["PF"].strip() == cpv.encode()
            and SONAME in raw["REQUIRES"].decode().split()
            and image.keys() == wanted,
            f"installed consumer package: {cpv}",
        )
        for case, path in entries:
            result = consumer_binary(raw, image[path], case, path, exports)
            binaries[case["case_id"]] = dict(result, gpkg_sha256=digest)
    return binaries


def library(blob, flags, expected):
    elf = ELFFile(io.BytesIO(blob))
    dynamic = elf.get_section_by_name(".dynamic")
    require(
        elf["e_type"] == "ET_DYN"
        and elf["e_machine"] == "EM_X86_64"
        and [t.soname for t in dynamic.iter_tags("DT_SONAME")] == [SONAME]
        and [t.needed for t in dynamic.iter_tags("DT_NEEDED")] == ["libc.so.6"]
        and flags["PROVIDES"] == "x86_64: " + SONAME
        and flags["NEEDED.ELF.2"] == f"X86_64;{REAL};{SONAME};;libc.so.6;x86_64",
        "ELF or installed metadata mismatch",
    )
    versions = {
        v["vd_ndx"]: [a.name for a in aux]
        for v, aux in elf.get_section_by_name(".gnu.version_d").iter_versions()
    }
    symbols = elf.get_section_by_name(".gnu.version")
    actual = unique(
        (name, versions[symbols.get_symbol(i)["ndx"]][0]) for i, name in functions(elf, ".dynsym")
    )
    require(actual == expected, "versioned function exports")
    return {
        "path": REAL,
        "sha256": sha(blob),
        "size": len(blob),
        "soname": SONAME,
        "needed": ["libc.so.6"],
        "build_ids": build_ids(elf),
        "versions": versions,
        "exports": len(actual),
    }


def direct_objects(items, blobs, source, expected):
    require(blobs[items["libmnl.map"]["sha256"]] == source[SCRIPT], "linker version script")
    definitions = {}
    for unit in UNITS:
        name = f".libs/{unit}.o"
        elf = ELFFile(io.BytesIO(blobs[items[name]["sha256"]]))
        files = [
            s.name
            for s in elf.get_section_by_name(".symtab").iter_symbols()
            if s["st_info"]["type"] == "STT_FILE"
        ]
        require(
            elf["e_type"] == "ET_REL"
            and elf["e_machine"] == "EM_X86_64"
            and files == [unit + ".c"],
            f"source file mismatch: {name}",
        )
        for _, symbol in functions(elf, ".symtab"):
            require(symbol not in definitions, "duplicate function")
            definitions[symbol] = {"unit": "src/" + files[0], "version": expected[symbol]}
    require(definitions.keys() == expected.keys(), "missing public functions")
    return definitions


def installations(root, source, files, blobs, target, aliases):
    installed, image = base_files(root, aliases)
    metadata_pkg, package_image = gpkg(blobs[target])
    require(image[REAL] == blobs[SHARED] != package_image[REAL], "wrong shared library")
    expected = version_map(files[SCRIPT])

    def describe(raw, payload, base):
        info = metadata(raw, source["package"], base)
        info["claims"] = image_checks(raw, payload, files)
        info["library"] = library(payload[REAL], info["flags"], expected)
        return info

    base = describe(installed, image, True)
    release = describe(metadata_pkg, package_image, False)
    delta = compare_ebuilds(
        installed[EBUILD], metadata_pkg[EBUILD], (root / "src" / PACKAGE / EBUILD).read_bytes()
    )
    result = {"base": base, "target": release, "ebuild_changes": delta}
    return result, recipe(root, installed, source["archive"])
