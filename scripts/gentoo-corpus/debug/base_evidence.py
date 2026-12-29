#!/usr/bin/env python3
"""Stage private evidence for exact installed owners. No capture or approval inputs."""

import argparse
import bz2
import difflib
import gzip
import hashlib
import json
import re
import sys
import tarfile
from pathlib import Path

REVISION = "ccdc15369331c3f30017552b19ee2e2250848f6e"
MANIFEST = "007cee97735b379933ba6a0880298b8872a81e5b8722f694b1a46fe5d8af035f"
SOURCES = "d816a027f196fc4fa25e17e3fa50815deac0e394"
URL = f"https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/resolve/{SOURCES}/"
BIN = "sys-devel/binutils-2.47"
GCC = "sys-devel/gcc-16.2.1_p20260926"
GLIBC = "sys-libs/glibc-2.43-r7"
NC = "sys-libs/ncurses-6.5_p20251220"
PATCH = "ncurses-6.5-20250104.patch.gz"
# Exact archive members. Source files contribute only their leading notice.
MEMBERS = {
    BIN: ("binutils-2.47.tar.xz", ["COPYING3", "ld/ldmain.c", "bfd/bfd.c"]),
    GCC: (
        "gcc-16-20260926.tar.xz",
        [
            "COPYING3",
            "COPYING3.LIB",
            "COPYING.RUNTIME",
            "libgcc/crtstuff.c",
            "libgcc/libgcc2.c",
            "libstdc++-v3/src/c++98/ios_init.cc",
            "lto-plugin/lto-plugin.c",
        ],
    ),
    GLIBC: ("glibc-2.43.tar.xz", ["LICENSES", "COPYING.LESSERv2", "COPYING.LIB"]),
    NC: ("ncurses-6.5.tar.gz", ["COPYING"]),
    "sys-libs/zlib-1.4": ("zlib-1.4.tar.xz", ["LICENSE"]),
    "sys-apps/portage-3.0.83-r1": ("portage-3.0.83.tar.bz2", ["COPYING", "LICENSE"]),
    "sys-devel/gcc-config-2.12.2": (
        "gcc-config-2.12.2.tar.xz",
        ["gcc-config", "gcc.eselect"],
    ),
}
NOTES = {
    GCC: [
        (
            "Check each runtime file and eligible compilation under COPYING.RUNTIME 3.1. "
            "Generic libgcc and libstdc++ texts describe older exceptions."
        ),
        "Review liblto_plugin separately under GPL-3+. Do not extend the runtime exception to it.",
    ],
    BIN: [
        "Reference linker. Check GPL and corresponding source obligations separately."
    ],
    GLIBC: ["Review per-file terms in LICENSES and LGPL relinking obligations."],
    NC: ["COPYING reflects the 20250104 patch, not the unpatched distribution."],
    "sys-apps/portage-3.0.83-r1": [
        "Check the BSD attribution in COPYING and generated ld.so.conf."
    ],
    "sys-devel/gcc-config-2.12.2": ["Review generated ld.so.conf entries separately."],
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def verify(path, digest):
    with path.open("rb") as stream:
        require(
            hashlib.file_digest(stream, "sha256").hexdigest() == digest,
            f"SHA-256 mismatch: {path}",
        )


def public(root):
    manifest = (root / "SHA256SUMS").read_bytes()
    require(sha(manifest) == MANIFEST, "wrong part-01 SHA256SUMS")
    hashes = {
        p: h
        for h, p in (line.split("  ", 1) for line in manifest.decode().splitlines())
    }

    def read(name):
        data = (root / name).read_bytes()
        require(sha(data) == hashes[name], f"wrong public file: {name}")
        return data

    pins = json.loads(read("provenance.json"))
    require(pins["sources"] == SOURCES, "wrong sources revision")
    rows = {r["cpv"]: r for r in json.loads(read("base-recipes.json"))}
    return pins, rows, read


def members(path, wanted):
    """Read named members only. Never extract paths or follow arbitrary links."""
    result = {}
    with tarfile.open(path) as tar:
        for entry in tar:
            key = entry.name.removeprefix("./")
            if key not in wanted:
                continue
            require(key not in result, f"duplicate member {key}")
            if key == "glibc-2.43/COPYING.LIB" and entry.issym():
                require(entry.linkname == "COPYING.LESSERv2", f"unexpected link {key}")
                result[key] = None
            else:
                require(
                    entry.isfile() and entry.size <= 16 << 20, f"invalid member {key}"
                )
                result[key] = tar.extractfile(entry).read()
    return result


LD = "usr/x86_64-pc-linux-gnu/binutils-bin/2.47/ld"


def installed(base, selected, linker_sha):
    wanted = set()
    for cpv in selected:
        for name in [
            "environment.bz2",
            cpv.split("/")[1] + ".ebuild",
            "RESTRICT",
            "LICENSE",
            "USE",
            "INHERITED",
            "CFLAGS",
            "CXXFLAGS",
            "BINPKGMD5",
        ]:
            wanted.add(f"var/db/pkg/{cpv}/{name}")
    contents = f"var/db/pkg/{BIN}/CONTENTS"
    if BIN in selected:
        wanted.update([LD, contents])
    files = members(base, wanted)
    if BIN in selected:
        require(
            sha(files.pop(LD)) == linker_sha
            and any(
                line.startswith(f"obj /{LD} ".encode())
                for line in files.pop(contents).splitlines()
            ),
            "reference linker or owner mismatch",
        )
    return files


def recipe(cpv, vdb, pinned, release):
    location = "var/db/pkg/" + cpv
    files = {
        k.removeprefix(location + "/"): v
        for k, v in vdb.items()
        if k.startswith(location + "/")
    }
    env = files.pop("environment.bz2")
    row = {
        "cpv": cpv,
        "location": location,
        "build_environment_sha256": sha(env),
        "ebuild_sha256": sha(files.pop(cpv.split("/")[1] + ".ebuild")),
    }
    saved = bz2.decompress(env)
    restrictions = re.findall(rb'^declare RESTRICT="([^"]*)"$', saved, re.MULTILINE)
    require(len(restrictions) == 1, f"{cpv}: missing or ambiguous RESTRICT")
    restrict = files.pop("RESTRICT", b"").decode().strip()
    require(
        set(restrict.split()) == set(restrictions[0].decode().split()),
        f"{cpv}: conflicting RESTRICT",
    )
    row["flags"] = {k: v.decode().strip() for k, v in files.items() if v.strip()}
    names = re.findall(rb'^declare -x A="([^"]*)"$', saved, re.MULTILINE)
    require(len(names) == 1, f"{cpv}: ambiguous installed A")
    archives = names[0].decode().split()
    row["archives"] = (
        pinned["archives"] if pinned else [release[name] for name in sorted(archives)]
    )
    require(
        sorted(archives) == sorted(a["file"] for a in row["archives"]),
        f"{cpv}: installed archive mismatch",
    )
    require(
        pinned == row if pinned else cpv == BIN, f"{cpv}: installed recipe mismatch"
    )
    for a in row["archives"]:
        if a["url"].startswith(URL):
            require(release.get(a["file"]) == a, f"{cpv}: release mismatch {a['file']}")
    return row, restrict


def header(name, data):
    if name.endswith((".c", ".cc")):
        if name.endswith(".cc"):
            start, sep, _ = data.partition(b"#include")
        else:
            end = data.find(b"*/", data.find(b"Copyright"))
            start, sep = data[: end + 2], end >= 0
        require(
            sep and b"Copyright" in start and b"General Public License" in start,
            f"incomplete header {name}",
        )
        if name.startswith(("libgcc/", "libstdc++")):
            require(
                b"GCC Runtime Library Exception" in start and b"3.1" in start,
                f"missing runtime exception {name}",
            )
        return start.rstrip() + b"\n"
    if name in ("gcc-config", "gcc.eselect"):
        return data.split(b"\n\n", 1)[0] + b"\n"
    return data


def notice(cpv, row, restrict, dist, read, output):
    def save(name, data):
        require(data.strip() and b"\0" not in data, f"invalid text {name}")
        path = output / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        return {"path": name, "sha256": sha(data)}

    expression = row["flags"]["LICENSE"]
    terms = {
        re.sub(r"(?<=\d)\+$", "", t)
        for t in expression.split()
        if t not in ("||", "(", ")")
    }
    texts = {}
    for term in sorted(terms):
        name = f"notices/{term}.txt"
        texts[term] = save(name, read(name))
    archive, names = MEMBERS[cpv]
    prefix = archive.split(".tar.")[0]
    wanted = [prefix + "/" + n for n in names]
    contents = members(dist / archive, wanted)
    upstream = []
    for name, key in zip(names, wanted):
        data = contents[key]
        if data is None:
            data = contents[prefix + "/COPYING.LESSERv2"]
        origin = {"member": key, "archive": archive, "member_sha256": sha(data)}
        if contents[key] is None:
            origin["link_target"] = "COPYING.LESSERv2"
        if cpv in (GLIBC, NC, "sys-libs/zlib-1.4"):
            origin["public_notice"] = f"notices/{prefix}-{name}.txt"
            published = read(origin["public_notice"])
            if cpv == NC:
                diff = list(
                    difflib.diff_bytes(
                        difflib.unified_diff,
                        data.splitlines(True),
                        published.splitlines(True),
                    )
                )
                patch = gzip.decompress((dist / PATCH).read_bytes())
                require(
                    len(diff) > 2
                    and b"/COPYING\t" in patch
                    and b"".join(diff[2:]) in patch,
                    "ncurses patch mismatch",
                )
                origin["patch"] = PATCH
                data = published
            require(data == published, f"upstream notice mismatch {key}")
        if name == "COPYING.RUNTIME":
            require(
                sha(data) == texts["gcc-runtime-library-exception-3.1"]["sha256"],
                "GCC runtime exception mismatch",
            )
        item = save("upstream/" + key, header(name, data))
        item.update(origin)
        upstream.append(item)
    return {
        "license": expression,
        "restrict": restrict,
        "texts": texts,
        "upstream": upstream,
        "exceptions": NOTES.get(cpv, []),
    }


def release_index(path, digest, selected):
    import pyarrow.parquet as pq

    verify(path, digest)
    index = {cpv: {} for cpv in selected}
    for r in pq.read_table(path).to_pylist():
        if r["cpv"] in index:
            entries = index[r["cpv"]]
            name = Path(r["file"]).name
            require(name not in entries, f"duplicate release archive {name}")
            entries[name] = {
                "file": name,
                "sha256": r["sha256"],
                "size": r["size"],
                "url": URL + r["file"],
            }
    return index


def stage(args):
    selected = sorted(args.owner or MEMBERS)
    require(
        set(selected) <= MEMBERS.keys() and len(set(selected)) == len(selected),
        "unknown or duplicate base owner",
    )
    pins, rows, read = public(args.public_part)
    index = release_index(
        args.source_index, pins["release_files"]["src/sources.parquet"], selected
    )
    verify(args.base_tar, pins["base_tar_sha256"])
    vdb = installed(args.base_tar, selected, pins["linker_sha256"])
    recipes, restrictions = [], {}
    for cpv in selected:
        row, restrict = recipe(cpv, vdb, rows.get(cpv), index[cpv])
        archives = {a["file"]: a for a in row["archives"]}
        require(
            MEMBERS[cpv][0] in archives and (cpv != NC or PATCH in archives),
            f"{cpv}: missing notice source",
        )
        for name, a in archives.items():
            path = args.distfiles / name
            require(path.stat().st_size == a["size"], f"wrong size {name}")
            verify(path, a["sha256"])
        recipes.append(row)
        restrictions[cpv] = restrict

    args.out.mkdir()
    owners = {}
    for row in recipes:
        cpv = row["cpv"]
        owners[cpv] = notice(
            cpv, row, restrictions[cpv], args.distfiles, read, args.out
        )

    def write(name, obj):
        data = (json.dumps(obj, sort_keys=True, indent=1) + "\n").encode()
        (args.out / name).write_bytes(data)
        return sha(data)

    digest = write("base-recipes.json", recipes)
    write(
        "base-evidence.json",
        {
            "owners": owners,
            "review_required": True,
            "revision": REVISION,
            "sources": SOURCES,
            "manifest_sha256": MANIFEST,
            "base_tar_sha256": pins["base_tar_sha256"],
            "base_recipes_sha256": digest,
            "source_index_sha256": pins["release_files"]["src/sources.parquet"],
            "reference_linker": {
                "path": LD,
                "sha256": pins["linker_sha256"],
                "owner": BIN,
            }
            if BIN in selected
            else None,
            "installed_only": sorted(set(selected) - rows.keys()),
        },
    )
    return digest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("public-part", "base-tar", "source-index", "distfiles", "out"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument(
        "--owner",
        action="append",
        choices=sorted(MEMBERS),
        help="repeat for an exact subset (default all seven)",
    )
    try:
        print(stage(parser.parse_args()))
    except (
        KeyError,
        ValueError,
        OSError,
        EOFError,
        tarfile.TarError,
        ImportError,
    ) as exc:
        sys.exit(f"base evidence: {exc}")


if __name__ == "__main__":
    main()
