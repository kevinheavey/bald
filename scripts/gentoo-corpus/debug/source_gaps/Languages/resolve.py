"""Stage the reviewed language source gap from the pinned public release."""

import argparse
import hashlib
import json
import re
import shutil
import sys
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import pyarrow as pa
import pyarrow.parquet as pq

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import sources
from source_gaps.Haskell import resolve as snapshot
from source_gaps.Libraries import resolve as mirrors

REV = "74401795299e7be1654b8dd0f72a8b41ab0f639e"
DEBUG = "51a9e0319ffde84b42b1c3d69bbe2b5962996fd34a2ffd739bb1f39edea1a49e"
CATEGORIES = ("dev-lang/", "dev-ruby/", "dev-go/")


def gap(invocations, debug, indexed):
    release = {c for c in invocations if c.startswith(CATEGORIES)}
    done = {r["cpv"] for r in debug if r["build_ok"] and r["bfd_exit"] == 0 and r["cases"] > 0}
    missing = release - done - indexed
    for category in CATEGORIES:
        group = {c for c in release if c.startswith(category)}
        print(category, len(group), "release,", len(group & done), "debug,",
              len((group - done) & indexed), "exact,", len(group & missing), "gap")
    return missing


def inputs(cache, pool):
    base = f"{mirrors.HF}/resolve/{REV}/"
    listing = mirrors.download(
        f"https://huggingface.co/api/datasets/{snapshot.DATA}/revision/{REV}", cache / "info"
    )
    paths = sorted((x["rfilename"] for x in json.loads(listing.read_text())["siblings"]
                    if re.fullmatch(r"gentoo-debug/(?:[\w-]+/)+packages\.parquet", x["rfilename"])),
                   key=Path)

    def public(name):
        return mirrors.download(base + name, cache / name)

    files = list(pool.map(public, paths))
    fingerprint = hashlib.sha256()
    for name, path in zip(paths, files):
        fingerprint.update(name.encode() + bytes.fromhex(mirrors.digest(path)))
    if fingerprint.hexdigest() != DEBUG:
        raise ValueError("incomplete or corrupt debug tables")

    # The release indexes and Gentoo snapshot are unchanged from the Haskell run.
    for name, (url, digest) in snapshot.INPUTS.items():
        if name in ("invocations.parquet", "release.parquet"):
            url = base + url.rsplit("/", 1)[1]
        sources.verify(mirrors.download(url, cache / name), digest, None, name)
    debug = pq.read_table(files, columns=["cpv", "build_ok", "bfd_exit", "cases"]).to_pylist()
    invocations = pq.read_table(cache / "invocations.parquet", columns=["cpv"])
    indexed = pq.read_table(cache / "sources.parquet").to_pylist()
    missing = gap(invocations["cpv"].to_pylist(), debug, {r["cpv"] for r in indexed})
    columns = ["cpv", "cp", "use", "restrict", "license", "tree_commit"]
    rows = [r for r in pq.read_table(cache / "release.parquet", columns=columns).to_pylist()
            if r["cpv"] in missing]
    if (len(rows) != len(missing) or {r["cpv"] for r in rows} != missing
            or any(r["tree_commit"] != snapshot.TREE for r in rows)):
        raise ValueError("missing or ambiguous release recipes")
    return rows, {Path(r["file"]).name: r for r in indexed}


# Reviewed SRC_URI for the pinned amd64 release USE sets, including renames,
# bootstrap archives, GHC's BUMP_LIBRARIES and unconditional documentation.
PYPY = "pypy3.12-v8.0.1-src.tar.gz pypy3.12-gentoo-patches-8.0.1.tar.xz"
SPECIAL = {
    "crystal": "{p}.gh.tar.gz {p}-1-linux-x86_64.tar.gz",
    "erlang": "{p}.tar.gz erlang_doc_man_29.0.tar.gz",
    "ghc": ("{p}-src.tar.xz hadrian-bootstrap-sources-9.6.2.tar.gz "
            "ghc-9.6.2-x86_64-alpine3_12-linux-static-int_native.tar.xz "
            "directory-1.3.9.0.tar.gz file-io-0.1.5.tar.gz"),
    "go": "go1.27.4.src.tar.gz",
    "go-licenses": "{p}.tar.gz {p}-vendor.tar.xz",
    "google-protobuf": "protobuf-34.2.tar.gz",
    "gopls": "{p}.tar.gz tools-gopls-v0.24.0-deps.tar.xz",
    "mlton": "{p}.src.tgz {p}-1.amd64-linux.tgz",
    "moarvm": "MoarVM-2026.09.tar.gz",
    "mrustc": "{p}.tar.gz rustc-1.90.0-src.tar.xz",
    "nim": "{p}.tar.xz nim-atlas-0.8.0.tar.gz",
    "nokogiri": "{p}-git.tgz",
    "oorexx": "oorexx-5.3.0-13196.tar.gz",
    "orc": "{p}.tar.xz",
    "pypy": PYPY,
    "pypy3-exe": PYPY,
    "python": "Python-3.14.10.tar.xz python-gentoo-patches-3.14.10_p1.tar.xz",
    "python-exec": "{p}.tar.bz2",
    "ruby": "{p}.tar.xz",
    "rust": "rustc-1.99.1-src.tar.xz rust-patches-1.98.1.tar.bz2",
    "swi-prolog": "swipl-11.0.0.tar.gz",
}


def select(row, recipe):
    pn = Path(row["cp"]).name
    p = re.sub(r"-r\d+$", "", Path(row["cpv"]).name)
    if pn in SPECIAL:
        return SPECIAL[pn].format(p=p).split()
    if pn in {"bcrypt_pbkdf", "bson", "grpc", "rdiscount", "ruby-filemagic", "ruby-ldap"}:
        return [p + ".gem"]
    if pn == "grass":
        crates = re.search(r'^CRATES="([^"]+)"', recipe, re.M)[1].split()
        return [p + ".gh.tar.gz", *(c.replace("@", "-") + ".crate" for c in crates)]
    if pn in {"eisl", "ispc", "lfe", "luau", "nprolog"}:
        return [p + ".gh.tar.gz"]
    names = [p + ".tar.gz"]
    if "-deps.tar.xz" in recipe:
        names.append(p + "-deps.tar.xz")
    return names


def plan(rows, files):
    plans, jobs = {}, {}
    for row in rows:
        cpv = row["cpv"]
        directory = row["cp"] + "/"
        recipe = files[directory + Path(cpv).name + ".ebuild"].decode()
        if mirrors.restricted(row, recipe):
            continue
        manifest = files[directory + "Manifest"].decode().splitlines()
        plans[cpv] = select(row, recipe)
        for name in plans[cpv]:
            fields, = [line.split() for line in manifest if line.startswith(f"DIST {name} ")]
            if jobs.setdefault(name, fields) != fields:
                raise ValueError(f"conflicting Manifests for {name}")
    return plans, jobs


def stage(cache, dest, row, files, items):
    cpv = row["cpv"]
    directory = row["cp"] + "/"
    recipe = directory + Path(cpv).name + ".ebuild"
    hashes = {}
    for name, data in files.items():
        if name in (recipe, directory + "Manifest", directory + "metadata.xml") or name.startswith(
                directory + "files/"):
            target = dest / "tree" / name
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
            hashes[name] = snapshot.sha(data)
    dist = dest / "build/distfiles"
    dist.mkdir(parents=True)
    archives = []
    for item in items:
        name = item["file"]
        shutil.copyfile(mirrors.cached(cache, item["url"], name), dist / name)
        sources.verify(dist / name, item["sha256"], item["size"], name)
        archives.append(dict(item, cpv=cpv, license=row["license"]))
    config = dict(row, ebuild=recipe, ebuild_sha256=hashes[recipe], files=[a["file"] for a in archives])
    record = dict(cpv=cpv, revision=REV, source_revision=sources.REV, configurations=[config],
                  files=hashes, archives=archives)
    (dest / "recipe.json").write_text(json.dumps(record, indent=2) + "\n")
    pq.write_table(pa.Table.from_pylist(archives, schema=sources.SOURCE_SCHEMA), dest / "sources.parquet")
    return archives


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    cache, out = args.cache, args.out
    out.mkdir(parents=True)
    with ThreadPoolExecutor(8) as pool:
        rows, index = inputs(cache, pool)
        files = snapshot.recipes(cache / "tree.tgz", rows)
        plans, jobs = plan(rows, files)

        def fetch(name):
            return mirrors.archive(cache, name, index, jobs[name])

        names = sorted(jobs, key=lambda n: -int(jobs[n][2]))
        results = dict(zip(names, pool.map(fetch, names)))

    report, archives = [], []
    for row in rows:
        cpv = row["cpv"]
        items = [results[n] for n in plans.get(cpv, [])]
        result = dict(cpv=cpv, revision=REV, archives=sum("sha256" in x for x in items))
        if not items:
            result.update(status="restricted", reason="release or recipe restriction")
        elif mirrors.status(items) == "resolved":
            with tempfile.TemporaryDirectory(dir=out) as tmp:
                dest = Path(tmp) / "stage"
                archives.extend(stage(cache, dest, row, files, items))
                (out / cpv).parent.mkdir(exist_ok=True)
                dest.rename(out / cpv)
            result.update(status="staged", configurations=1)
        else:
            result.update(status=mirrors.status(items),
                          errors={x["file"]: x["errors"] for x in items if "errors" in x})
        report.append(result)
    (out / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    pq.write_table(pa.Table.from_pylist(archives, schema=sources.SOURCE_SCHEMA), out / "sources.parquet")
    print(dict(Counter(r["status"] for r in report)), len(archives), "verified rows")
    return int(any(r["status"] != "staged" for r in report))


if __name__ == "__main__":
    raise SystemExit(main())
