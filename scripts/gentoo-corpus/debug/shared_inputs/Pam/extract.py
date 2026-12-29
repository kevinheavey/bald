"""Recover private shared-input evidence from verified local release files."""

import argparse
import bz2
import hashlib
import json
import re
import sys
import tarfile
from pathlib import Path

import duckdb

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from base_evidence import SOURCES, URL, require, sha, verify

REV = "74401795299e7be1654b8dd0f72a8b41ab0f639e"
PART = "gentoo-debug/recovery-20261230/w001/part-01"
PAM = "sys-libs/pam-1.7.2"
CRYPT = "sys-libs/libxcrypt-4.5.2-r1"
NOTES = {
    PAM: [
        "Preserve the BSD and GPL alternatives. Check individual overrides and all prior "
        "and current notices under COPYING. No separate linking exception assumed."
    ],
    CRYPT: [
        "Review LGPL-2.1+ relinking and source duties, DES attribution, 0BSD, "
        "alg-sm3 ISC terms, byteorder.h waiver and crypt-bcrypt public-domain fallback.",
        "Autoconf exceptions in LICENSING concern build helpers. No library exception assumed.",
        "Installed KEYWORDS has ~arm where the snapshot has arm. Verify patch application.",
    ],
}
TEXTS = {
    PAM: ["BSD", "GPL-2"],
    CRYPT: ["LGPL-2.1", "public-domain", "BSD", "BSD-2", "0BSD", "ISC", "CC0-1.0"],
}


def manifest(folder, digest):
    verify(folder / "SHA256SUMS", digest)
    return {
        name: h
        for h, name in (
            line.split("  ", 1)
            for line in (folder / "SHA256SUMS").read_text().splitlines()
        )
    }


def inputs(root, db, pins):
    for name in ("invocations.parquet", "objects.parquet", "licenses.parquet"):
        verify(root / name, pins["release_files"][name])
    rows = db.execute(
        """
        WITH records AS (SELECT unnest(inputs) AS i FROM read_parquet(?))
        SELECT i.owner, i.path, i.real_path, i.symlinks, i.sha256, o.size,
               o.pack, o.offset, o.stored_size, o.packages, count(*) AS occurrences
        FROM records JOIN read_parquet(?) o ON i.sha256 = o.sha256
        WHERE o.shared AND i.owner IN (?, ?) AND i.size = o.size
        GROUP BY ALL ORDER BY 1, 2, 3, 4, 5
    """,
        [str(root / "invocations.parquet"), str(root / "objects.parquet"), PAM, CRYPT],
    )
    columns = [d[0] for d in rows.description]
    results = [dict(zip(columns, row)) for row in rows.fetchall()]
    for row in results:
        row["symlinks"] = json.loads(row["symlinks"])
    require({r["owner"] for r in results} == NOTES.keys(), "missing shared owner")
    return results


def installed(mirror, rows, digest):
    base = mirror / "base.tar"
    verify(base, digest)
    wanted = {r["real_path"] for r in rows}
    wanted.update(s["link"] for r in rows for s in r["symlinks"])
    for cpv in NOTES:
        for key in (
            "LICENSE",
            "RESTRICT",
            "CONTENTS",
            "environment.bz2",
            "USE",
            "INHERITED",
            "CFLAGS",
            "CXXFLAGS",
            "BINPKGMD5",
            cpv.split("/")[1] + ".ebuild",
        ):
            wanted.add(f"/var/db/pkg/{cpv}/{key}")
    data, links = {}, {}
    with tarfile.open(base, "r:") as tar:
        for m in tar:
            name = "/" + m.name.removeprefix("./")
            if name in wanted:
                if m.issym():
                    links[name] = m.linkname
                else:
                    require(m.isfile(), name)
                    data[name] = tar.extractfile(m).read()
    for r in rows:
        contents = data[f"/var/db/pkg/{r['owner']}/CONTENTS"].decode().splitlines()
        path = r["real_path"]
        payload = data[path]
        verify(mirror / "blobs" / str(r["offset"]), r["sha256"])
        require(sha(payload) == r["sha256"] and len(payload) == r["size"], path)
        md5 = hashlib.md5(payload, usedforsecurity=False).hexdigest()
        require(any(l.startswith(f"obj {path} {md5} ") for l in contents), path)
        for s in r["symlinks"]:
            link, target = s["link"], s["target"]
            require(links[link] == target, link)
            if link != "/lib64":
                require(
                    any(l.startswith(f"sym {link} -> {target} ") for l in contents),
                    link,
                )
    return data


def notices(archive, cpv, save):
    top = "Linux-PAM-1.7.2" if cpv == PAM else "libxcrypt-4.5.2"
    docs = (
        {"AUTHORS", "COPYING", "Copyright"}
        if cpv == PAM
        else {"AUTHORS", "COPYING.LIB", "LICENSING", "THANKS"}
    )
    dirs = {"libpam", "libpam_internal", "libpam_misc"} if cpv == PAM else {"lib"}
    result = []
    with tarfile.open(archive) as tar:
        for m in tar:
            if not m.isfile():
                continue
            name = Path(m.name).relative_to(top)
            if str(name) in docs:
                docs.remove(str(name))
                text = tar.extractfile(m).read()
            elif cpv == CRYPT and str(name) == "aclocal.m4":
                # pkg.m4 build exception, lines 938–958 in this exact distribution.
                text = b"".join(tar.extractfile(m).read().splitlines(True)[937:958])
            elif name.parts[0] in dirs and m.name.endswith((".c", ".h", ".h.in")):
                # Several PAM headers put the actual grant after the declarations.
                raw = tar.extractfile(m).read()
                blocks = [
                    b.group()
                    for b in re.finditer(rb"/\*.*?\*/", raw, re.S)
                    if not raw[: b.start()].strip()
                    or re.search(
                        rb"copyright|written by|license|public domain|\(c\) \d|@",
                        b.group(),
                        re.I,
                    )
                ]
                if not blocks:
                    continue
                text = b"\n\n".join(blocks)
            else:
                continue
            result.append(save(m.name, text))
    require(not docs, str(docs))
    return result


def extract(mirror, out):
    pilot = mirror / "pilot"
    sums = manifest(
        pilot, "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"
    )
    verify(pilot / "provenance.json", sums["provenance.json"])
    pins = json.loads((pilot / "provenance.json").read_bytes())
    require(pins["sources"] == SOURCES, "source revision")
    hashes = manifest(mirror, pins["release_files"]["src/SHA256SUMS"])

    def source(path):
        verify(mirror / path, hashes[path])
        return mirror / path

    def save(name, data):
        dest = out / "sources" / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
        return {"path": name, "sha256": sha(data)}

    with duckdb.connect(config={"threads": 3}) as db:
        rows = inputs(mirror / "root", db, pins)
        licenses = dict(
            db.execute(
                "SELECT cpv, license FROM read_parquet(?)",
                [str(mirror / "root/licenses.parquet")],
            ).fetchall()
        )
        index = db.execute(
            "SELECT * FROM read_parquet(?) WHERE cpv IN (?, ?) ORDER BY cpv",
            [str(source("sources.parquet")), PAM, CRYPT],
        ).fetchall()
    require([r[0] for r in index] == sorted(NOTES), "source rows")
    data = installed(mirror, rows, pins["base_tar_sha256"])
    out.mkdir(parents=True)
    owners, recipes, provenance = {}, [], {}
    for cpv, path, size, digest, license in index:
        archive = source(path)
        require(archive.stat().st_size == size and hashes[path] == digest, path)
        location = "var/db/pkg/" + cpv
        prefix = "/" + location + "/"
        files = {k[len(prefix) :]: v for k, v in data.items() if k.startswith(prefix)}
        contents = files.pop("CONTENTS")
        env = files.pop("environment.bz2")
        saved = bz2.decompress(env)
        require(
            re.findall(rb'^declare -x A="([^"]*)"$', saved, re.M)
            == [archive.name.encode()],
            "installed archives",
        )
        restrict = files.pop("RESTRICT", b"").strip()
        require(
            re.findall(rb'^declare RESTRICT="([^"]*)"$', saved, re.M) == [restrict],
            "installed restrictions",
        )
        directory = "gentoo/sys-libs/" + ("pam" if cpv == PAM else "libxcrypt")
        ebuild = cpv.split("/")[1] + ".ebuild"
        original = files.pop(ebuild)
        expected = (
            original
            if cpv == PAM
            else original.replace(b" amd64 ~arm arm64 ", b" amd64 arm arm64 ")
        )
        paths = [f"{directory}/{ebuild}", f"{directory}/Manifest"]
        if cpv == CRYPT:
            paths.extend(
                f"{directory}/files/libxcrypt-4.5.2-{p}.patch"
                for p in ("const", "getrandom")
            )
        tree = {p: sha(source(p).read_bytes()) for p in paths}
        require(sha(expected) == tree[paths[0]], "ebuild difference")
        raw = archive.read_bytes()
        dist = f"DIST {archive.name} {size} BLAKE2B {hashlib.blake2b(raw).hexdigest()} SHA512 {hashlib.sha512(raw).hexdigest()}"
        require(dist in (mirror / paths[1]).read_text().splitlines(), "DIST mismatch")
        flags = {k: v.decode().strip() for k, v in files.items() if v.strip()}
        require(flags["LICENSE"] == license == licenses[cpv], "LICENSE mismatch")
        recipes.append(
            {
                "cpv": cpv,
                "location": location,
                "flags": flags,
                "build_environment_sha256": sha(env),
                "ebuild_sha256": sha(original),
                "archives": [
                    {
                        "file": archive.name,
                        "size": size,
                        "sha256": digest,
                        "url": URL + path,
                    }
                ],
            }
        )
        provenance[cpv] = {"contents_sha256": sha(contents), "tree_files": tree}
        owners[cpv] = {
            "license": license,
            "restrict": restrict.decode(),
            "exceptions": NOTES[cpv],
            "upstream": notices(archive, cpv, save),
            "texts": {
                n: save(
                    "gentoo/licenses/" + n, source("gentoo/licenses/" + n).read_bytes()
                )
                for n in TEXTS[cpv]
            },
        }
    for name, value in {
        "base-recipes": recipes,
        "evidence": {"packages": {}, "owners": owners},
        "ownership": {
            "revision": REV,
            "pilot": PART,
            "sources": SOURCES,
            "base_tar_sha256": pins["base_tar_sha256"],
            "installed": provenance,
            "inputs": rows,
        },
    }.items():
        (out / f"{name}.json").write_text(
            json.dumps(value, indent=2, sort_keys=True) + "\n"
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mirror", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    extract(args.mirror, args.out)
