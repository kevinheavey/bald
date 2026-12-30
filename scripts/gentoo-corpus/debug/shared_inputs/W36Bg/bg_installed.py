"""Read verified release package members and installed ELF evidence in memory."""

import bz2
import hashlib
import io
import json
import re
import subprocess
import tarfile
import tempfile
from pathlib import Path

import zstandard
from elftools.elf.elffile import ELFFile

from owner_paths import contents
from review_owners import require, sha, unique
from shared_inputs.W36Bg.bg_sources import (
    CPV, DIST, EBUILD, INHERITED, LICENSE, PF, UPSTREAM, USE,
)
from validate import decode_member

REAL = "/usr/lib64/libbg.so.2.0.0"
CLI = "/usr/lib64/bglibs/libbg-cli.a"
LIB = "9a43a9da95db33a74e790a7a4b45648cc9d2d7bf47689c5dae72d25748b4d6e0"
STATIC = "33690a66a0d7304260245070826e2410d9d7aa5472765ffc320908a81b8c51f1"
DEP = "dd01410dc5f275f2c70a688cd33737a6e20b185414be285a4d327c38750ec878"
SYMLINKS = {
    "/usr/lib64/libbg.so": "libbg.so.2.0.0",
    "/usr/lib64/libbg.so.2": "libbg.so.2.0.0",
    "/usr/lib64/bglibs/libbg.so": "libbg.so.2.0.0",
    "/usr/lib64/bglibs/libbg.so.2": "libbg.so.2.0.0",
    "/usr/lib64/bglibs/libbg.so.2.0.0": "../libbg.so.2.0.0",
}


def md5(data):
    return hashlib.md5(data, usedforsecurity=False).hexdigest()


def pack_object(data, row, start=0):
    offset = row["offset"] - start
    size = row["stored_size"]
    require(offset >= 512 and offset + size <= len(data), "invalid pack offset")
    header = tarfile.TarInfo.frombuf(data[offset - 512:offset], "utf8", "strict")
    require(header.isfile() and header.name == row["sha256"] + ".zst"
            and header.size == size, "wrong pack member")
    raw = decode_member(data[offset:offset + size], row["size"])
    require(len(raw) == row["size"] and sha(raw) == row["sha256"], "wrong object bytes")
    return raw


def archive(data, prefix):
    """Return files and literal symlinks. No tar path is extracted or followed."""
    files, links = {}, {}
    with tarfile.open(fileobj=io.BytesIO(data), mode="r:") as tar:
        for entry in tar:
            if entry.isdir():
                continue
            path = entry.name.removeprefix(prefix + "/")
            require(path != entry.name and path not in files and path not in links
                    and all(p not in ("", ".", "..") for p in path.split("/")),
                    f"bad or duplicate member {entry.name}")
            if entry.issym() and prefix == "image":
                links[path] = entry.linkname
            else:
                require(entry.isfile(), f"expected regular file {entry.name}")
                files[path] = tar.extractfile(entry).read()
    return files, links


def gpkg(blob, cpv, build=""):
    category, pf = cpv.split("/")
    package, _ = archive(blob, pf + build)
    manifest = package.pop("Manifest").decode()
    require(set(package) == {"gpkg-1", "metadata.tar.zst", "image.tar.zst"}
            and not package["gpkg-1"], "unexpected GPKG structure")
    # Portage writes the two algorithms in either order.
    lines = unique((line.split()[1], line.split()) for line in manifest.splitlines())
    require(lines.keys() == package.keys(), "incomplete GPKG Manifest")
    for key, data in package.items():
        kind, _, size, h1, v1, h2, v2 = lines[key]
        require(kind == "DATA" and int(size) == len(data)
                and {h1: v1, h2: v2} == {"SHA512": hashlib.sha512(data).hexdigest(),
                                        "BLAKE2B": hashlib.blake2b(data).hexdigest()},
                f"GPKG Manifest mismatch {key}")

    def unpack(kind):
        data = zstandard.ZstdDecompressor().decompress(
            package[kind + ".tar.zst"], max_output_size=16 << 20, allow_extra_data=False
        )
        return archive(data, kind)

    meta, _ = unpack("metadata")
    require(meta["CATEGORY"].decode().strip() == category and meta["PF"].decode().strip() == pf,
            "GPKG identity mismatch")
    image, links = unpack("image")
    return meta, {"/" + k: v for k, v in image.items()}, {"/" + k: v for k, v in links.items()}


def elf(data, kind):
    obj = ELFFile(io.BytesIO(data))
    require(obj["e_machine"] == "EM_X86_64" and obj["e_type"] == "ET_" + kind.upper()
            and obj.elfclass == 64 and obj.little_endian, "unexpected ELF")
    return obj


def defined(obj, section=".symtab"):
    return sorted(s.name for s in obj.get_section_by_name(section).iter_symbols()
                  if s["st_shndx"] != "SHN_UNDEF" and s["st_info"]["bind"] == "STB_GLOBAL")


def installed_elf(meta, path, data):
    kind = "exec" if path == "/usr/bin/crc-gentab" else "dyn"
    obj = elf(data, kind)
    (build_id,) = [n.n_desc for n in obj.get_section_by_name(".note.gnu.build-id").iter_notes()
                   if n.n_type == "NT_GNU_BUILD_ID"]
    section = obj.get_section_by_name(".dynamic")
    needed = [t.needed for t in section.iter_tags("DT_NEEDED")] if section else []
    names = [t.soname for t in section.iter_tags("DT_SONAME")] if section else []
    soname = "libbg.so.2" if path == REAL else ""
    require(names == ([soname] if soname else []) and
            f"X86_64;{path};{soname};;{','.join(needed)};x86_64"
            in meta["NEEDED.ELF.2"].decode().splitlines(), f"NEEDED mismatch {path}")
    result = dict(size=len(data), sha256=sha(data), build_id=build_id, kind=kind,
                  needed=needed, soname=soname)
    if path == REAL:
        symbols = defined(obj, ".dynsym")
        result.update(exports=len(symbols), exports_sha256=sha("\n".join(symbols).encode()),
                      surfrand=[s for s in symbols if s.startswith("surfrand_")])
    return result


def metadata(meta, source, tree, dependency):
    fields = ("SLOT", "USE", "LICENSE", "IUSE", "BUILD_TIME", "repository", "KEYWORDS",
              "CFLAGS", "CXXFLAGS", "LDFLAGS", "CHOST", "EAPI", "INHERITED")
    flags = {k: meta[k].decode().strip() for k in fields}
    require(("BUILD_ID" in meta) == dependency and "RESTRICT" not in meta
            and json.loads(meta["REPO_REVISIONS"]) == {"gentoo": tree}
            and flags["repository"] == "gentoo" and flags["INHERITED"] == INHERITED
            and flags["LICENSE"] == LICENSE and flags["USE"] == USE
            and flags["SLOT"] == "0/2" and flags["EAPI"] == "8"
            and flags["CHOST"] == "x86_64-pc-linux-gnu", "GPKG metadata mismatch")
    if dependency:
        require(meta["BUILD_ID"].strip() == b"1", "wrong dependency build")
        flags["BUILD_ID"] = "1"
    ebuild = sha(meta[PF + ".ebuild"])
    require(ebuild == source["files"][EBUILD], "installed ebuild mismatch")
    env = bz2.decompress(meta["environment.bz2"])
    for key in ("FFLAGS", "FCFLAGS"):
        require(env.splitlines().count(f'declare -x {key}="-O2 -pipe"'.encode()) == 1,
                f"saved {key}")
    for key in ("CFLAGS", "CXXFLAGS", "LDFLAGS", "EAPI", "SLOT", "CHOST", "INHERITED",
                "USE", "LICENSE", "PF", "A", "RESTRICT", "SRC_URI"):
        expected = {"PF": PF, "A": DIST, "RESTRICT": "", "SRC_URI": UPSTREAM, **flags}[key]
        values = re.findall(rb'^declare (?:-x )?' + key.encode() + rb'="([^"]*)"$', env, re.M)
        require(len(values) == 1 and values[0].decode().strip() == expected, f"saved {key}")
    patches = " ".join(f'[{i}]="/var/tmp/portage/{CPV}/files/{n}"'
                       for i, n in enumerate(source["patch_order"]))
    require(re.findall(rb"^declare -a PATCHES=.*$", env, re.M)
            == [f"declare -a PATCHES=({patches})".encode()], "saved patches differ")
    return dict(flags=flags, ebuild_sha256=ebuild, saved_restrict="",
                saved_fortran={"FFLAGS": "-O2 -pipe", "FCFLAGS": "-O2 -pipe"},
                build_environment_sha256=sha(meta["environment.bz2"]))


def static_libraries(image, rules, exports):
    """Check the installed archives, including libtool's renamed duplicate basenames."""
    results = {}
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "lib.a"
        for name, data in sorted(image.items()):
            if not name.endswith(".a"):
                continue
            require(data.startswith(b"!<arch>\n"), "not a regular archive")
            path.write_bytes(data)
            names = subprocess.check_output(["ar", "t", path], text=True).splitlines()
            stem = Path(name).stem
            expected = [Path(n).name for n in rules[stem]]
            require(len(set(names)) == len(names)
                    and [re.sub(r"^lt\d+-", "", n) for n in names] == expected,
                    f"wrong {name} archive members")
            detail = {}
            for member in names if stem == "libbg-cli" else [n for n in names if n == "surfrand.o"]:
                body = subprocess.check_output(["ar", "p", path, member])
                detail[member] = {"sha256": sha(body), "defines": defined(elf(body, "rel"))}
            if stem == "libbg":
                require(len(exports) == 5 and detail["surfrand.o"]["defines"] == exports,
                        "missing surfrand functions")
            results[name] = dict(size=len(data), sha256=sha(data), members=names, evidence=detail)
    require(set(rules) == {Path(n).stem for n in results}, "incomplete static libraries")
    return results


def generated_headers(image, files):
    """Infer the selected fragments from installed bytes. Do not run probes."""
    make = files["Makefile"]
    directives = re.findall(rb"echo '(#include <(?:sys/)?time.h>)'", make)
    require(len(directives) == 2 and b"\n".join(directives) + b"\n"
            == image["/usr/include/bglibs/systime.h"], "systime.h mismatch")
    data = image["/usr/include/bglibs/sysdeps.h"]
    observed = files["sysdeps-head.h"]
    chosen = ["sysdeps-head.h"]
    for name in re.findall(rb"\./choose [clr]+\s+(\w+)", make):
        options = [f"sys/has{name.decode()}.h{i}" for i in (0, 1)]
        (key,) = [k for k in options if data.startswith(files[k], len(observed))]
        chosen.append(key)
        observed += files[key]
    require(len(chosen) == 34 and observed + files["sysdeps-tail.h"] == data,
            "sysdeps.h mismatch")
    chosen.append("sysdeps-tail.h")
    return dict(sysdeps=[(k, sha(files[k])) for k in chosen],
                systime=[line.decode() for line in directives])


def inspect_build(blob, source, files, tree, rules, dependency):
    meta, image, links = gpkg(blob, CPV, "-1" if dependency else "")
    require(links == SYMLINKS, "library symlinks differ")
    info = metadata(meta, source, tree, dependency)
    if dependency:
        require("CONTENTS" not in meta, "unexpected dependency CONTENTS")
        info["flags"]["BINPKGMD5"] = md5(blob)
    else:
        claims = unique((c["path"], c) for c in contents(CPV, meta["CONTENTS"]))
        require(claims.keys() == image.keys() | links.keys()
                and all(claims[k]["md5"] == md5(v) for k, v in image.items())
                and all(claims[k]["target"] == v for k, v in links.items()), "bad CONTENTS")
        info.update(contents_sha256=sha(meta["CONTENTS"]), claims=len(claims))

    doc = "/usr/share/doc/" + PF + "/"
    for name in ("ANNOUNCEMENT", "NEWS", "README", "ChangeLog", "TODO"):
        require(bz2.decompress(image[doc + name + ".bz2"]) == files[name], name)
    require(image[doc + "VERSION"] == files["VERSION"]
            and image[doc + "html/jquery.js"] == files["doc/html/jquery.js"], "installed docs")
    headers = {}
    for path, data in image.items():
        if not path.startswith("/usr/include/"):
            continue
        key = path.replace("/usr/include/bglibs/", "include/").removeprefix("/usr/include/")
        if key not in ("include/sysdeps.h", "include/systime.h"):
            if key not in files:
                key = key.removeprefix("include/")  # Top-level uint*.h in INSTHIER.
            require(files[key] == data, f"installed header {path}")
        headers[path] = sha(data)
    require(len(headers) == 59, "header count")
    info["generated_headers"] = generated_headers(image, files)
    elfs = {k: installed_elf(meta, k, v) for k, v in image.items() if v.startswith(b"\x7fELF")}
    libraries = static_libraries(image, rules, elfs[REAL]["surfrand"])
    info.update(gpkg_sha256=sha(blob), gpkg_size=len(blob), elfs=elfs,
                symlinks=links, headers=headers, archives=libraries)
    return info, image
