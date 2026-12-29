#!/usr/bin/env python3
# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow"]
# ///
"""Recover missing dev-haskell source rows for the pinned public corpus."""

import argparse
import hashlib
import json
import re
import shutil
import tarfile
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from http.client import HTTPException
from pathlib import Path
from urllib.error import HTTPError
from urllib.request import urlopen

import pyarrow as pa
import pyarrow.parquet as pq

REV = "ccdc15369331c3f30017552b19ee2e2250848f6e"
SOURCE = "d816a027f196fc4fa25e17e3fa50815deac0e394"
TREE = "57dec8dc002a965c647f8d7acd4ffb459e7a31fc"
DATA = "kheavey/gentoo-linker-corpus"
BASE = f"https://huggingface.co/datasets/{DATA}"
RELEASE = f"{BASE}/resolve/{REV}/"
INDEX = f"{BASE}-sources/resolve/{SOURCE}/"
DEBUG_HASH = "04695c784c842317f818b776896cf603985e9dd2e9f6b8384fae23dd5f0481f3"
INPUTS = {
    "invocations.parquet": (RELEASE + "invocations.parquet",
                            "0034a69853a423494e2bcf6a69b27b3cbd75790d293f93db39f4fdecb870fbd5"),
    "release.parquet": (RELEASE + "packages.parquet",
                        "5a1cf236ec31604aab5a8f4d89249a40b5620f6223e36fd30e1b3c2541c05c51"),
    "sources.parquet": (INDEX + "sources.parquet",
                        "ced4198fb5053b630111b723e75ce6d7ec3384feeafb0659679c056392441e79"),
    "tree.tgz": (f"https://codeload.github.com/gentoo/gentoo/tar.gz/{TREE}",
                 "a7a45c78c6961a6fd90fae0e8f034ba3a60c0baaafbdd5ddaf88cd9af6ab6ce0"),
}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def cached(path, url, digest=None):
    if not path.exists():
        path.parent.mkdir(exist_ok=True, parents=True)
        with tempfile.TemporaryDirectory(dir=path.parent) as tmp:
            part = Path(tmp) / "download"
            with urlopen(url, timeout=180) as src, part.open("wb") as dst:
                shutil.copyfileobj(src, dst)
            part.replace(path)
    if digest and sha(path.read_bytes()) != digest:
        raise ValueError(f"wrong digest for {path}")
    return path


def indexes(cache, pool):
    for name, (url, digest) in INPUTS.items():
        cached(cache / name, url, digest)
    listing = cached(cache / "files.json", f"https://huggingface.co/api/datasets/{DATA}/revision/{REV}")
    paths = sorted(item["rfilename"] for item in json.loads(listing.read_text())["siblings"]
                   if re.fullmatch(r"gentoo-debug/(?:[\w-]+/)+packages\.parquet", item["rfilename"]))

    def fetch(name):
        return cached(cache / "debug" / name, RELEASE + name)

    files = list(pool.map(fetch, paths))
    sums = "".join(f"{name}:{sha(path.read_bytes())}\n" for name, path in zip(paths, files))
    if sha(sums.encode()) != DEBUG_HASH:
        raise ValueError("incomplete or corrupt debug package tables")
    debug = pq.read_table(files, columns=["cpv", "build_ok", "bfd_exit", "cases"]).to_pylist()
    release = pq.read_table(cache / "invocations.parquet", columns=["cpv"])["cpv"].to_pylist()
    sources = pq.read_table(cache / "sources.parquet").to_pylist()
    gap = missing(release, debug, sources)
    columns = ["cp", "cpv", "tree_commit", "license", "use", "restrict"]
    packages = pq.read_table(cache / "release.parquet", columns=columns).to_pylist()
    rows = [r for r in packages if r["cpv"] in gap]
    if len(rows) != len(gap) or {r["cpv"] for r in rows} != gap:
        raise ValueError("missing or ambiguous release metadata")
    return rows, {Path(r["file"]).name: r for r in sources}


def missing(release, debug, sources):
    cpvs = {c for c in release if c.startswith("dev-haskell/")}
    done = {r["cpv"] for r in debug if r["build_ok"] and r["bfd_exit"] == 0 and r["cases"] > 0}
    absent = cpvs - done - {r["cpv"] for r in sources}
    print(f"release={len(cpvs)} debug={len(cpvs & done)} exact={len(cpvs - done - absent)} gap={len(absent)}")
    return absent


def recipes(path, rows):
    wanted = {r["cp"] for r in rows}
    files = {}
    with tarfile.open(path, "r|gz") as tree:
        for item in tree:
            name = item.name.removeprefix(f"gentoo-{TREE}/")
            if item.isfile() and "/".join(name.split("/")[:2]) in wanted:
                files[name] = tree.extractfile(item).read()
    return files


class Restricted(ValueError):
    pass


def plan(row, text):
    """Only the literal forms in this tree and haskell-cabal.eclass."""
    if re.search(r"\b(fetch|mirror|bindist)\b", row["restrict"]) or re.search(
            r"(?m)^\s*RESTRICT\+?=.*\b(fetch|mirror|bindist)\b", text):
        raise Restricted("RESTRICT")
    if row["tree_commit"] != TREE or not re.search(r"^inherit .*haskell-cabal", text, re.M):
        raise ValueError("unsupported recipe")
    pf = row["cpv"].split("/")[1]
    p = re.sub(r"-r\d+$", "", pf)
    pn = row["cp"].split("/")[1]
    pv = p.removeprefix(pn + "-")
    cabal = re.search(r'^CABAL_PN="([\w-]+)"', text, re.M)
    upstream = (cabal[1] if cabal else pn) + "-" + pv
    hackage = "https://hackage.haskell.org/package/"
    uris = re.findall(r'^SRC_URI(\+?)="([^"]*)"', text, re.M)
    if len(uris) > 1 or ("SRC_URI" in text and not uris):
        raise ValueError("unknown SRC_URI")
    for append, uri in uris:
        if append:
            if pf == "alex-3.5.4.2" and uri.strip().startswith("doc? (") and "doc" not in row["use"].split():
                continue
            raise ValueError("unknown appended source")
        if uri == "${GIT_REPO}/archive/${GIT_COMMIT}.tar.gz -> ${GIT_P}.tar.gz":
            commit = re.search(r'^GIT_COMMIT="([0-9a-f]{40})"', text, re.M)[1]
            return {f"cabal-{commit}.tar.gz": f"https://github.com/haskell/cabal/archive/{commit}.tar.gz"}
        if pf == "hadrian-9.8.4-r1":
            return {f"ghc-{pv}-src.tar.xz": f"https://downloads.haskell.org/ghc/{pv}/ghc-{pv}-src.tar.xz"}
        if uri == hackage + "${MY_P}/${MY_P}.tar.gz":
            my = re.search(r'^MY_PN="([\w-]+)"', text, re.M)[1] + "-" + pv
            return {my + ".tar.gz": f"{hackage}{my}/{my}.tar.gz"}
        if pf == "nats-1.1.2-r1":
            return {p + ".tar.gz": f"{hackage}{p}/{p}.tar.gz",
                    pf + ".cabal": f"{hackage}{p}/revision/3.cabal"}
        if uri == hackage + "${P}/${P}.tar.gz":
            return {p + ".tar.gz": f"{hackage}{p}/{p}.tar.gz"}
        raise ValueError("unsupported SRC_URI")
    result = {p + ".tar.gz": f"{hackage}{upstream}/{upstream}.tar.gz"}
    rev = re.search(r"^CABAL_HACKAGE_REVISION=(\d+)$", text, re.M)
    if rev:
        result[f"{p}-rev{rev[1]}.cabal"] = f"{hackage}{upstream}/revision/{rev[1]}.cabal"
    return result


def verify(data, fields, indexed=None):
    size, blake, bsum, algo, digest = fields
    if (len(data) != int(size) or blake != "BLAKE2B" or algo != "SHA512"
            or hashlib.blake2b(data).hexdigest() != bsum or hashlib.sha512(data).hexdigest() != digest):
        raise ValueError("Manifest mismatch")
    if indexed and (indexed["size"] != len(data) or indexed["sha256"] != sha(data)):
        raise ValueError("source index mismatch")


def archive(cache, name, upstream, fields, indexed):
    prefix = hashlib.blake2b(name.encode()).hexdigest()[:2]
    urls = [f"https://distfiles.gentoo.org/distfiles/{prefix}/{name}", upstream]
    if indexed:
        urls.insert(0, INDEX + indexed["file"])
    errors = []
    for url in urls:
        path = cache / "verified" / sha(url.encode())
        try:
            if path.exists():
                data = path.read_bytes()
            else:
                with urlopen(url, timeout=45) as response:
                    data = response.read(int(fields[0]) + 1)
            verify(data, fields, indexed if url.startswith(INDEX) else None)
            if not path.exists():
                with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as tmp:
                    tmp.write(data)
                Path(tmp.name).replace(path)
            return data, url
        except HTTPError as exc:
            if exc.code in (401, 403, 451):
                raise Restricted(f"HTTP {exc.code} at {url}") from exc
            errors.append(str(exc))
        except (OSError, HTTPException, ValueError) as exc:
            errors.append(str(exc))
    raise ValueError(", ".join(errors))


def stage(row, files, index, cache, out):
    cpv = row["cpv"]
    directory = row["cp"] + "/"
    recipe = directory + cpv.split("/")[1] + ".ebuild"
    report = dict(cpv=cpv, status="missing", archives=0, errors={})
    try:
        wanted = plan(row, files[recipe].decode())
        manifest = {}
        for line in files[directory + "Manifest"].decode().splitlines():
            if line.startswith("DIST "):
                _, name, *fields = line.split()
                manifest[name] = fields
    except (KeyError, ValueError) as exc:
        report.update(status="restricted" if isinstance(exc, Restricted) else "missing", reason=str(exc))
        return report

    archives = []
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        dest = Path(tmp) / "stage"
        dist = dest / "build/distfiles"
        dist.mkdir(parents=True)
        for name, upstream in wanted.items():
            try:
                data, url = archive(cache, name, upstream, manifest[name], index.get(name))
            except Restricted as exc:
                report.update(status="restricted", reason=str(exc))
                return report
            except (KeyError, ValueError) as exc:
                report["errors"][name] = str(exc)
                continue
            (dist / name).write_bytes(data)
            archives.append(dict(cpv=cpv, file=name, url=url, sha256=sha(data),
                                 size=len(data), license=row["license"]))
            report["archives"] += 1
        if report["errors"]:
            report["status"] = "partial" if archives else "missing"
            return report
        hashes = {}
        for name, data in files.items():
            if name in (recipe, directory + "Manifest", directory + "metadata.xml") or name.startswith(
                    directory + "files/"):
                target = dest / "tree" / name
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(data)
                hashes[name] = sha(data)
        config = dict(row, ebuild=recipe, ebuild_sha256=hashes[recipe], files=list(wanted))
        record = dict(cpv=cpv, revision=REV, source_revision=SOURCE, configurations=[config],
                      files=hashes, archives=archives)
        (dest / "recipe.json").write_text(json.dumps(record, indent=2) + "\n")
        pq.write_table(pa.Table.from_pylist(archives), dest / "sources.parquet")
        dest.rename(out / cpv)
        report["status"] = "staged"
        return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    (args.cache / "verified").mkdir(parents=True, exist_ok=True)
    with ThreadPoolExecutor(8) as pool:
        rows, index = indexes(args.cache, pool)
        files = recipes(args.cache / "tree.tgz", rows)
        args.out.mkdir(parents=True)
        (args.out / "dev-haskell").mkdir()
        results = []
        for result in pool.map(lambda r: stage(r, files, index, args.cache, args.out), rows):
            print(json.dumps(result), flush=True)
            results.append(result)
    (args.out / "report.json").write_text(json.dumps(results, indent=2) + "\n")
    print(Counter(r["status"] for r in results))
    return int(any(r["status"] != "staged" for r in results))


if __name__ == "__main__":
    raise SystemExit(main())
