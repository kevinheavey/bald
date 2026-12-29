#!/usr/bin/env python3
"""Extract private OpenSSL installed evidence offline from the pinned pilot base."""

import argparse
import hashlib
import json
import re
import sys
import tarfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import base_evidence as base
from base_evidence import require, sha, verify

CPV = "dev-libs/openssl-3.5.9"
PF = "openssl-3.5.9"
ARCHIVE = PF + ".tar.gz"
REVISION = "74401795299e7be1654b8dd0f72a8b41ab0f639e"
PART = "gentoo-debug/recovery-20261230/w001/part-01"
PILOT = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"
MANIFEST = "d6a58d5dc7f9a40bfea32483e808d0d1cff6d6bac51f6ac2307b357ee0fdb54e"
EBUILD = "10fafe04db4955188661525674f516036beeca8220a8180857d4c8cb37a09428"
DIGESTS = {
    ARCHIVE: "603f5602e2eef00d77fbd429d34dcd5822bb301757a1bc9cdb24c670f1eb859a",
    ARCHIVE
    + ".asc": "bdccf2057a7c4ae377b40e832cb8c632ae8b532d4fb64cc7b843066eee748f89",
}


def checksums(path, digest):
    verify(path, digest)
    return dict(line.split("  ", 1)[::-1] for line in path.read_text().splitlines())


def provenance(root):
    sums = checksums(root / "SHA256SUMS", PILOT)
    for name in ("provenance.json", "base-recipes.json", "invocations.parquet"):
        verify(root / name, sums[name])
    pins = json.loads((root / "provenance.json").read_bytes())
    require(pins["sources"] == base.SOURCES, "wrong sources revision")
    rows = json.loads((root / "base-recipes.json").read_bytes())
    require(all(r["cpv"] != CPV for r in rows), "unexpected pilot recipe")
    release = pins["release_files"]
    index = base.release_index(root / "index", release["src/sources.parquet"], [CPV])
    require(not index[CPV], "unexpected release source row")
    sources = checksums(root / "sums", release["src/SHA256SUMS"])
    require(not DIGESTS.keys() & {Path(p).name for p in sources}, "unexpected distfile")
    verify(root / "Apache-2.0", sources["gentoo/licenses/Apache-2.0"])
    verify(root / "base.tar", pins["base_tar_sha256"])
    return pins


def distfiles(root):
    verify(root / "Manifest", MANIFEST)
    verify(root / (PF + ".ebuild"), EBUILD)
    lines = (root / "Manifest").read_text().splitlines()
    result = {}
    for name, digest in DIGESTS.items():
        (entry,) = [
            line.split() for line in lines if line.startswith("DIST " + name + " ")
        ]
        _, _, size, b2, blake, s512, sha512 = entry
        path = root / name
        require(path.stat().st_size == int(size), f"wrong size {name}")
        verify(path, digest)
        for algorithm, expected in ((b2, blake), (s512, sha512)):
            with path.open("rb") as stream:
                actual = hashlib.file_digest(stream, algorithm.lower()).hexdigest()
            require(actual == expected, f"{algorithm} mismatch {name}")
        bucket = hashlib.blake2b(name.encode()).hexdigest()[:2]
        result[name] = {
            "file": name,
            "size": int(size),
            "sha256": digest,
            "url": f"https://distfiles.gentoo.org/distfiles/{bucket}/{name}",
        }
    return result


def notices(root, out):
    def save(path, data):
        dest = out / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
        return {"path": path, "sha256": sha(data)}

    names = [
        "LICENSE.txt",
        "AUTHORS.md",
        "ACKNOWLEDGEMENTS.md",
        "ssl/ssl_lib.c",
        "crypto/cryptlib.c",
        "crypto/LPdir_unix.c",
        "crypto/seed/seed.c",
        "crypto/aria/aria.c",
        "crypto/x509/v3_pci.c",
        "crypto/aes/asm/aes-x86_64.pl",
    ]
    keys = [PF + "/" + name for name in names]
    files = base.members(root / ARCHIVE, keys)
    upstream = []
    for key in keys:
        data = files[key]
        text = data
        if key.endswith(".c"):
            text = re.match(rb"(?:/\*.*?\*/\s*)+", data, re.S)[0]
        elif key.endswith(".pl"):
            text = re.match(rb"(?:#[^\n]*\n|\n)+", data)[0]
            require(b"CRYPTOGAMS" in text, "missing assembly terms")
        require(b"\0" not in text and text.strip(), f"invalid notice {key}")
        item = save("upstream/" + key, text)
        upstream.append(
            dict(item, archive=ARCHIVE, member=key, member_sha256=sha(data))
        )
    generic = save("notices/Apache-2.0.txt", (root / "Apache-2.0").read_bytes())
    return {
        "texts": {"Apache-2.0": generic},
        "upstream": upstream,
        "exceptions": [
            "Review file-specific terms including LPdir, KISA and CRYPTOGAMS. "
            "No linking exception inferred from the package name.",
        ],
    }


def libraries(path):
    """Require agreement between VDB ownership records and actual tar entries."""
    contents = f"var/db/pkg/{CPV}/CONTENTS"
    aliases = {
        f"usr/lib64/lib{name}.so": f"lib{name}.so.3" for name in ("ssl", "crypto")
    }
    wanted = {contents, *aliases, *(name + ".3" for name in aliases)}
    files = {}
    with tarfile.open(path) as archive:
        for entry in archive:
            key = entry.name.removeprefix("./")
            if key not in wanted:
                continue
            require(key not in files, f"duplicate member {key}")
            if key in aliases:
                require(
                    entry.issym() and entry.linkname == aliases[key],
                    f"wrong link {key}",
                )
                files[key] = entry.linkname
            else:
                require(entry.isfile() and 0 < entry.size <= 16 << 20, f"invalid {key}")
                files[key] = archive.extractfile(entry).read()
    require(files.keys() == wanted, f"missing installed files {wanted - files.keys()}")
    records = files.pop(contents).decode().splitlines()
    result = {}
    for link, dest in aliases.items():
        real = link + ".3"
        data = files[real]
        md5 = hashlib.md5(data, usedforsecurity=False).hexdigest()
        for key, prefix in (
            (link, f"sym /{link} -> {dest}"),
            (real, f"obj /{real} {md5}"),
        ):
            rows = [line for line in records if line.split()[1] == "/" + key]
            require(
                len(rows) == 1 and rows[0].rsplit(" ", 1)[0] == prefix,
                f"CONTENTS mismatch {key}",
            )
            result["/" + key] = {
                "contents": rows[0],
                "resolved": "/" + real,
                "sha256": sha(data),
                "size": len(data),
            }
    return result


def recipe(vdb, sources):
    location = "var/db/pkg/" + CPV
    flags = {
        name: vdb[location + "/" + name].decode().strip()
        for name in ("BINPKGMD5", "CFLAGS", "CXXFLAGS", "INHERITED", "LICENSE", "USE")
    }
    require(flags["LICENSE"] == "Apache-2.0", "unexpected installed license")
    require(not {"test", "verify-sig"} & set(flags["USE"].split()), "unexpected USE")
    pinned = {
        "cpv": CPV,
        "location": location,
        "flags": flags,
        "ebuild_sha256": EBUILD,
        "build_environment_sha256": "ac624b4607622bd1ed9f84268627f43272f4db96e71c0d1839947db6c7f96378",
        "archives": [sources[ARCHIVE]],
    }
    row, restrict = base.recipe(CPV, vdb, pinned, {})
    require(restrict == "test", "unexpected installed RESTRICT")
    return row, restrict


def stage(root, out):
    import pyarrow.parquet as pq

    pins = provenance(root)
    sources = distfiles(root)
    vdb = base.installed(root / "base.tar", [CPV], pins["linker_sha256"])
    row, restrict = recipe(vdb, sources)
    paths = libraries(root / "base.tar")
    inputs = pq.read_table(root / "invocations.parquet", columns=["inputs"]).to_pylist()
    hashes = {entry["sha256"] for entry in paths.values()}
    require(
        not any(
            item["owner"] == CPV
            or item["sha256"] in hashes
            or item["real_path"] in paths
            for case in inputs
            for item in case["inputs"]
        ),
        "unexpected pilot OpenSSL input",
    )

    out.mkdir(mode=0o700)
    owner = notices(root, out)
    owner.update(license=row["flags"]["LICENSE"], restrict=restrict)

    def write(name, obj):
        data = (json.dumps(obj, sort_keys=True, indent=1) + "\n").encode()
        (out / name).write_bytes(data)
        return sha(data)

    digest = write("base-recipes.json", [row])
    write(
        "base-evidence.json",
        {
            "review_required": True,
            "revision": REVISION,
            "part": PART,
            "manifest_sha256": PILOT,
            "base_tar_sha256": pins["base_tar_sha256"],
            "base_recipes_sha256": digest,
            "sources": base.SOURCES,
            "source_index_sha256": pins["release_files"]["src/sources.parquet"],
            "tree": pins["tree"],
            "gentoo_manifest_sha256": MANIFEST,
            "owners": {CPV: owner},
            "installed_paths": {CPV: paths},
            "additional_distfile": sources[ARCHIVE + ".asc"],
            "gaps": [
                "No pilot base recipe or matching pilot input. Capture assignments remain unverified.",
                "No release source row or mirrored distfile in the pinned sources dataset.",
                "Signature bytes checked only. verify-sig disabled and signature not authenticated.",
                "No top-level NOTICE. Selected source headers only. Review third-party attribution, "
                "generated code, consumer exceptions and source obligations separately.",
                "Build not reproduced. No proof of complete corresponding source.",
            ],
        },
    )
    return digest


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    try:
        print(stage(args.cache, args.out))
    except (OSError, ValueError, KeyError, tarfile.TarError) as exc:
        sys.exit(f"SSLBase: {exc}")
