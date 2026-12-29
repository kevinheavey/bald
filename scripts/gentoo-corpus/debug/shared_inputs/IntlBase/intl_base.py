#!/usr/bin/env python3
"""Extract private IntlBase evidence offline from the pinned debug runtime."""

import argparse
import bz2
import hashlib
import json
import re
import sys
import tarfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import base_evidence as base
from base_evidence import require, sha
from review_notices import checked, unique

REVISION = "74401795299e7be1654b8dd0f72a8b41ab0f639e"
PART = "gentoo-debug/recovery-20261230/w001/part-01"
MANIFEST = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"
UNI = "dev-libs/libunistring-1.4.2"
IDN = "net-dns/libidn2-2.3.8"
NSL = "net-libs/libnsl-2.0.1"
NOTICES = {
    UNI: (
        "AUTHORS",
        "THANKS",
        "COPYING.LIB",
        "doc/libunistring.texi",
        "lib/unistr/u8-strlen.c",
    ),
    IDN: (
        "AUTHORS",
        "COPYING.LESSERv3",
        "COPYINGv2",
        "COPYING.unicode",
        "lib/lookup.c",
        "lib/punycode.c",
    ),
    NSL: (
        "src/do_ypcall.c",
        "src/yp_xdr.c",
        "src/rpcsvc/ypupd.h",
        "src/rpcsvc/ypclnt.h",
    ),
}
NOTES = {
    UNI: [
        "Separate README library alternatives from the manual's FDL or GPL terms. "
        "Check individual gnulib files including u8-strlen.c (LGPL 2.1 or later).",
    ],
    IDN: [
        "Check library alternatives separately from GPL auxiliary programs, "
        "Unicode data in static storage and Costello's Punycode conditions.",
    ],
    NSL: [
        "AUTHORS is empty. Check Kukuk's version 2.1 wording against Gentoo's "
        "2.1+ and retain Oracle's BSD conditions and FSF headers.",
    ],
}


def manifest(path, digest):
    base.verify(path, digest)
    return unique(line.split("  ", 1)[::-1] for line in path.read_text().splitlines())


def excerpt(name, data):
    if name.endswith((".c", ".h")):
        # Include consecutive comments, especially the second Punycode block.
        match = re.match(rb"(?:/\*.*?\*/\s*)+", data, re.S)
        require(match and b"Copyright" in match[0], f"missing header {name}")
        return match[0]
    if name.endswith(".texi"):
        start = data.index(b"@titlepage")
        return data[
            start : data.index(b"@end titlepage", start) + len(b"@end titlepage")
        ]
    return data


def notices(cpv, row, restrict, root, sums, out):
    def save(path, data):
        require(data.strip() and b"\0" not in data, f"empty or invalid {path}")
        dest = out / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
        return {"path": path, "sha256": sha(data)}

    expression = row["flags"]["LICENSE"]
    texts = {}
    terms = set(expression.split()) - {"||", "(", ")"}
    if cpv == UNI:
        terms.add("LGPL-2.1")  # u8-strlen.c
    for term in sorted(terms):
        term = re.sub(r"(?<=\d)\+$", "", term)
        path = "gentoo/licenses/" + term
        texts[term] = save(f"notices/{term}.txt", checked(root, path, sums[path]))
        texts[term]["url"] = base.URL + path

    (archive,) = row["archives"]
    prefix = cpv.split("/")[1] + "/"
    names = ("README", "COPYING", *NOTICES[cpv])
    files = base.members(root / archive["file"], [prefix + n for n in names])
    upstream = []
    for name in names:
        key = prefix + name
        require(key in files, f"missing upstream notice {key}")
        data = files[key]
        item = save("upstream/" + key, excerpt(name, data))
        item.update(member=key, member_sha256=sha(data), archive=archive["file"])
        upstream.append(item)
    return dict(
        license=expression,
        restrict=restrict,
        texts=texts,
        upstream=upstream,
        exceptions=NOTES[cpv],
    )


def sources(root, pins):
    release = pins["release_files"]
    sums = manifest(root / "srcsums", release["src/SHA256SUMS"])
    index = base.release_index(
        root / "sources.parquet", release["src/sources.parquet"], NOTICES
    )
    for cpv, entries in index.items():
        require(len(entries) == 1, f"{cpv}: expected one source")
        (archive,) = entries.values()
        path = root / archive["file"]
        require(
            sums[archive["url"].removeprefix(base.URL)] == archive["sha256"],
            f"{cpv}: conflicting source hashes",
        )
        require(path.stat().st_size == archive["size"], f"wrong size {path}")
        base.verify(path, archive["sha256"])
    return sums, index


def library_paths(cpv):
    name = {
        UNI: "libunistring.so.5.2.1",
        IDN: "libidn2.so.0.4.0",
        NSL: "libnsl.so.3.0.0",
    }[cpv]
    return ["/usr/lib64/" + name.rsplit(".", i)[0] for i in (0, 2, 3)]


def ownership(cpv, contents, files):
    real, *links = library_paths(cpv)
    result = {}
    data = files[real]
    require(
        isinstance(data, bytes) and data.startswith(b"\x7fELF"), f"invalid ELF {real}"
    )
    digest = hashlib.md5(data, usedforsecurity=False).hexdigest()
    for path in [real, *links]:
        lines = [
            line.split()
            for line in contents.decode().splitlines()
            if line.split()[1] == path
        ]
        require(len(lines) == 1, f"{cpv}: missing or duplicate {path}")
        if path == real:
            expected = ["obj", path, digest]
        else:
            expected = ["sym", path, "->", Path(real).name]
            require(files[path] == expected[-1], f"unexpected link {path}")
        require(lines[0][:-1] == expected, f"{cpv}: CONTENTS mismatch {path}")
        result[path] = dict(owner=cpv, resolved=real, sha256=sha(data), size=len(data))
    return result


def installed(tar):
    wanted = {p for cpv in NOTICES for p in library_paths(cpv)}
    wanted.update(f"/var/db/pkg/{cpv}/CONTENTS" for cpv in NOTICES)
    files = {}
    with tarfile.open(tar) as archive:
        for entry in archive:
            path = "/" + entry.name.removeprefix("./")
            if path in wanted:
                require(path not in files, f"duplicate {path}")
                if entry.issym() and path.startswith("/usr/"):
                    files[path] = entry.linkname
                else:
                    require(entry.isfile() and entry.size < 16 << 20, f"invalid {path}")
                    files[path] = archive.extractfile(entry).read()
    require(files.keys() == wanted, f"missing paths {sorted(wanted - files.keys())}")
    return files


def build_inputs(cpv, row, root, sums, gaps):
    pf = cpv.split("/")[1]
    folder = "gentoo/" + cpv.rsplit("-", 1)[0] + "/"
    ebuild = folder + pf + ".ebuild"
    paths = [ebuild]
    if cpv == UNI:
        paths.append(folder + "files/libunistring-1.4.2-nodocs.patch")
    paths.extend(
        f"gentoo/eclass/{ec}.eclass" for ec in row["flags"]["INHERITED"].split()
    )
    for path in paths:
        checked(root, path, sums[path])
    if sums[ebuild] != row["ebuild_sha256"]:
        gaps.append(f"{cpv}: release ebuild differs from installed ebuild")
    return {p: sums[p] for p in paths}


def recipe(cpv, vdb, entries):
    location = "var/db/pkg/" + cpv
    fields = {
        k.removeprefix(location + "/"): v
        for k, v in vdb.items()
        if k.startswith(location + "/")
    }
    row = dict(
        cpv=cpv,
        location=location,
        archives=list(entries.values()),
        ebuild_sha256=sha(fields.pop(cpv.split("/")[1] + ".ebuild")),
        build_environment_sha256=sha(fields.pop("environment.bz2")),
    )
    fields.pop("RESTRICT", None)
    row["flags"] = {k: v.decode().strip() for k, v in fields.items() if v.strip()}
    # No published recipe for these CPVs. Cross-check the installed archive
    # selection and RESTRICT declaration against the verified VDB and index.
    return base.recipe(cpv, vdb, row, entries)


def stage(root, out):
    pilot = manifest(root / "SHA256SUMS", MANIFEST)
    pins = json.loads(checked(root, "provenance.json", pilot["provenance.json"]))
    require(pins["sources"] == base.SOURCES, "wrong source revision")
    sums, index = sources(root, pins)
    tar = root / "base.tar"
    base.verify(tar, pins["base_tar_sha256"])
    vdb = base.installed(tar, NOTICES, pins["linker_sha256"])
    files = installed(tar)
    recipes, owners, paths, builds = [], {}, {}, {}
    gaps = [
        "No capture-specific ownership or linkage evidence.",
        "No build replay or proof of build-time eclass identity.",
        "Selected headers only. Per-file attribution and exception coverage unverified.",
    ]
    out.mkdir()
    for cpv in NOTICES:
        row, restrict = recipe(cpv, vdb, index[cpv])
        records = files["/" + row["location"] + "/CONTENTS"]
        saved = bz2.decompress(vdb[row["location"] + "/environment.bz2"])
        for field in ("USE", "LICENSE"):
            values = re.findall(
                rb"^declare -x " + field.encode() + rb'="([^"]*)"$', saved, re.M
            )
            require(
                values == [row["flags"][field].encode()], f"{cpv}: conflicting {field}"
            )
        if cpv == UNI:
            require(
                b"/files/libunistring-1.4.2-nodocs.patch" in saved,
                "missing nodocs patch reference",
            )
        paths.update(ownership(cpv, records, files))
        builds[cpv] = dict(
            contents_sha256=sha(records),
            installed_ebuild=row["location"] + "/" + cpv.split("/")[1] + ".ebuild",
            source_files=build_inputs(cpv, row, root, sums, gaps),
        )
        owners[cpv] = notices(cpv, row, restrict, root, sums, out)
        recipes.append(row)

    def write(name, obj):
        data = (json.dumps(obj, sort_keys=True, indent=2) + "\n").encode()
        (out / name).write_bytes(data)
        return sha(data)

    digest = write("base-recipes.json", recipes)
    write(
        "base-evidence.json",
        dict(
            revision=REVISION,
            part=PART,
            manifest_sha256=MANIFEST,
            sources=base.SOURCES,
            source_manifest_sha256=pins["release_files"]["src/SHA256SUMS"],
            source_index_sha256=pins["release_files"]["src/sources.parquet"],
            base_tar_sha256=pins["base_tar_sha256"],
            base_recipes_sha256=digest,
            owners=owners,
            installed_paths=paths,
            builds=builds,
            review_required=True,
            gaps=gaps,
        ),
    )
    return digest


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inputs", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    try:
        print(stage(args.inputs, args.out))
    except (
        ValueError,
        KeyError,
        OSError,
        ImportError,
        tarfile.TarError,
        EOFError,
    ) as exc:
        sys.exit(f"IntlBase evidence: {exc}")
