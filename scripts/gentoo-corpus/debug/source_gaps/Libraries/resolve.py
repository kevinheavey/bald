"""Recover reviewed Gentoo release distfiles for three library categories."""

import argparse
import hashlib
import json
import re
import shutil
import subprocess
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from urllib.parse import quote

import pyarrow as pa
import pyarrow.parquet as pq

PUBLIC = "ccdc15369331c3f30017552b19ee2e2250848f6e"
SOURCES = "d816a027f196fc4fa25e17e3fa50815deac0e394"
TREE = "57dec8dc002a965c647f8d7acd4ffb459e7a31fc"
HF = "https://huggingface.co/datasets/kheavey/gentoo-linker-corpus"
RAW = f"https://raw.githubusercontent.com/gentoo/gentoo/{TREE}/"
CATEGORIES = ("dev-cpp/", "dev-libs/", "sci-libs/")


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


class Restricted(ValueError):
    pass


def download(url, path):
    if not path.exists():
        path.parent.mkdir(exist_ok=True, parents=True)
        with tempfile.TemporaryDirectory(dir=path.parent) as tmp:
            part = Path(tmp) / "download"
            result = subprocess.run(
                [
                    "curl",
                    "-q",
                    "--proto",
                    "=https",
                    "--retry",
                    "2",
                    "--max-time",
                    "600",
                    "-fsSL",
                    url,
                    "-o",
                    part,
                    "-w",
                    "%{http_code}",
                ],
                check=False,
                stdout=subprocess.PIPE,
                text=True,
            )
            if result.stdout in ("401", "403", "451"):
                raise Restricted(f"HTTP {result.stdout} for {url}")
            result.check_returncode()
            part.replace(path)
    return path


def indexes(cache):
    root = cache / "data/info"
    listing = download(
        f"https://huggingface.co/api/datasets/kheavey/gentoo-linker-corpus/revision/{PUBLIC}",
        cache / "info",
    )
    paths = sorted(
        (
            x["rfilename"]
            for x in json.loads(listing.read_text())["siblings"]
            if x["rfilename"].startswith("gentoo-debug/")
            and x["rfilename"].endswith("/packages.parquet")
        ),
        key=Path,
    )
    if any(".." in Path(p).parts for p in paths):
        raise ValueError("unsafe path")

    def public(name):
        return download(f"{HF}/resolve/{PUBLIC}/{quote(name)}", root / name)

    with ThreadPoolExecutor(8) as pool:
        debug = list(pool.map(public, paths))
    fingerprint = hashlib.sha256()
    for name, path in zip(paths, debug):
        fingerprint.update(name.encode() + bytes.fromhex(digest(path)))
    if (
        fingerprint.hexdigest()
        != "184303623c2c8708cf906b896991dba7753f11f1674648b579e39769a800f13d"
    ):
        raise ValueError("incomplete or modified debug packages")
    src = download(
        f"{HF}-sources/resolve/{SOURCES}/sources.parquet",
        cache / "data/si/sources.parquet",
    )
    inv, pkg = public("invocations.parquet"), public("packages.parquet")
    for path, expected in [
        (inv, "0034a69853a423494e2bcf6a69b27b3cbd75790d293f93db39f4fdecb870fbd5"),
        (pkg, "5a1cf236ec31604aab5a8f4d89249a40b5620f6223e36fd30e1b3c2541c05c51"),
        (src, "ced4198fb5053b630111b723e75ce6d7ec3384feeafb0659679c056392441e79"),
    ]:
        if digest(path) != expected:
            raise ValueError(f"bad index {path}")
    return inv, pkg, debug, src


def gap(inv, pkg, debug, src):
    release = {
        c
        for c in pq.read_table(inv, columns=["cpv"])["cpv"].to_pylist()
        if c.startswith(CATEGORIES)
    }
    done = {
        r["cpv"]
        for path in debug
        for r in pq.read_table(path, columns=["cpv", "build_ok"]).to_pylist()
        if r["build_ok"]
    }
    rows = pq.read_table(src).to_pylist()
    missing = release - done - {r["cpv"] for r in rows}
    cols = ["cpv", "cp", "license", "restrict", "tree_commit", "use"]
    packages = {r["cpv"]: r for r in pq.read_table(pkg, columns=cols).to_pylist()}
    print(len(release), "release,", len(release & done), "debug,", len(missing), "gap")
    return [packages[c] for c in sorted(missing)], {
        Path(r["file"]).name: r for r in rows
    }


def recipes(cache, packages):
    def fetch(row):
        if row["tree_commit"] != TREE:
            raise ValueError(row["cpv"])
        names = [row["cpv"].split("/")[1] + ".ebuild", "Manifest"]
        return [
            download(
                RAW + quote(row["cp"] + "/" + name), cache / "tree" / row["cp"] / name
            )
            for name in names
        ]

    with ThreadPoolExecutor(8) as pool:
        pairs = list(pool.map(fetch, packages))
    # Bind the reviewed filenames (including the common P.tar.gz case) to
    # the complete ordered gap and exact recipe bytes. Never guess on drift.
    fingerprint = hashlib.sha256()
    for pair in pairs:
        for path in pair:
            fingerprint.update(bytes.fromhex(digest(path)))
    if (
        fingerprint.hexdigest()
        != "8884c0b5d8c3d5dd769a694fc5137b9a447efc11f5d316d668ca1ab3f4e8d9c9"
    ):
        raise ValueError("recipe set differs from reviewed revision")
    return pairs


def restricted(row, recipe):
    assignments = re.findall(
        r"""(?m)^\s*(?:export\s+)?RESTRICT\+?=("[^"]*"|'[^']*'|[^\n]*)""",
        recipe.replace("\\\n", ""),
    )
    return bool(
        re.search(
            r"\b(fetch|mirror|bindist)\b", " ".join([row["restrict"], *assignments])
        )
    )


def names_for(cpv, exceptions):
    p = re.sub(r"-r\d+$", "", cpv.split("/")[1])
    return exceptions.get(cpv, [p + ".tar.gz"])


def locations(name, shared):
    if name in shared:
        yield f"{HF}-sources/resolve/{SOURCES}/" + quote(shared[name]["file"])
    prefix = hashlib.blake2b(name.encode()).hexdigest()[:2]
    for base in [
        "distfiles.gentoo.org/distfiles",
        "mirror.csclub.uwaterloo.ca/gentoo-distfiles/distfiles",
    ]:
        yield f"https://{base}/{prefix}/{quote(name)}"


def verify(path, fields, indexed):
    size = int(fields[2])
    hashes = dict(zip(fields[3::2], fields[4::2], strict=True))
    if path.stat().st_size != size:
        raise ValueError("size mismatch")
    for algorithm in ("BLAKE2B", "SHA512"):
        with path.open("rb") as stream:
            if (
                hashlib.file_digest(stream, algorithm.lower()).hexdigest()
                != hashes[algorithm]
            ):
                raise ValueError(algorithm + " mismatch")
    sha = digest(path)
    if indexed and (size, sha) != (indexed["size"], indexed["sha256"]):
        raise ValueError("index mismatch")
    return sha


def archive(cache, name, shared, fields):
    errors = []
    for url in locations(name, shared):
        path = cached(cache, url, name)
        try:
            download(url, path)
            sha = verify(path, fields, shared.get(name))
            return {"file": name, "url": url, "sha256": sha, "size": int(fields[2])}
        except Restricted as exc:
            return {"file": name, "restricted": True, "errors": [str(exc)]}
        except (ValueError, subprocess.CalledProcessError) as exc:
            errors.append(str(exc))
    return {"file": name, "errors": errors}


SCHEMA = pa.schema(
    [
        ("cpv", pa.string()),
        ("file", pa.string()),
        ("url", pa.string()),
        ("sha256", pa.string()),
        ("size", pa.int64()),
        ("license", pa.string()),
    ]
)


def status(items):
    if any(item.get("restricted") for item in items):
        return "restricted"
    count = sum("sha256" in item for item in items)
    if not count:
        return "missing"
    return "resolved" if count == len(items) else "partial"


def cached(cache, url, name):
    return cache / "archives" / hashlib.sha256(url.encode()).hexdigest() / name


def stage(cache, out, row, pair, archives):
    dest = out / row["cpv"]
    tree = dest / "tree" / row["cp"]
    tree.mkdir(parents=True)
    files = {}
    for source in pair:
        shutil.copyfile(source, tree / source.name)
        files[row["cp"] + "/" + source.name] = digest(source)
    dist = dest / "build/distfiles"
    dist.mkdir(parents=True)
    for item in archives:
        name = item["file"]
        shutil.copyfile(cached(cache, item["url"], name), dist / name)
    pq.write_table(
        pa.Table.from_pylist(archives, schema=SCHEMA), dest / "sources.parquet"
    )
    record = dict(**row, revision=PUBLIC, files=files, archives=archives)
    (dest / "recipe.json").write_text(json.dumps(record, indent=2) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    cache, out = args.cache, args.out
    out.mkdir(parents=True)
    packages, shared = gap(*indexes(cache))
    pairs = recipes(cache, packages)
    lines = Path(__file__).with_name("archives.txt").read_text().splitlines()
    exceptions = {key: names for key, *names in map(str.split, lines)}
    jobs = {}
    plans = {}
    for row, (recipe, manifest) in zip(packages, pairs):
        cpv = row["cpv"]
        if restricted(row, recipe.read_text()):
            continue
        names = names_for(cpv, exceptions)
        for name in names:
            (fields,) = [
                line.split()
                for line in manifest.read_text().splitlines()
                if line.startswith("DIST " + name + " ")
            ]
            if jobs.setdefault(name, fields) != fields:
                raise ValueError(f"conflicting Manifests for {name}")
        plans[cpv] = names

    def fetch(name):
        return archive(cache, name, shared, jobs[name])

    with ThreadPoolExecutor(8) as pool:
        results = dict(zip(jobs, pool.map(fetch, jobs)))
    report = []
    sources = []
    for row, pair in zip(packages, pairs):
        cpv = row["cpv"]
        items = [results[n] for n in plans.get(cpv, [])]
        state = status(items) if cpv in plans else "restricted"
        report.append({"cpv": cpv, "status": state, "archives": items})
        if state == "resolved":
            archives = [dict(cpv=cpv, license=row["license"], **x) for x in items]
            stage(cache, out, row, pair, archives)
            sources.extend(archives)
        else:
            print(state, cpv)
    (out / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    pq.write_table(
        pa.Table.from_pylist(sources, schema=SCHEMA), out / "sources.parquet"
    )
    print(dict(Counter(r["status"] for r in report)), len(sources), "verified rows")
    return int(len(sources) == 0 or any(r["status"] != "resolved" for r in report))


if __name__ == "__main__":
    raise SystemExit(main())
