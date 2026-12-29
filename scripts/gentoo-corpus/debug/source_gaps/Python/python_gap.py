"""Reproduce the dev-python gap from anonymous, pinned public metadata."""

import hashlib
import json
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import NamedTemporaryFile

import pyarrow.parquet as pq

RELEASE = "ccdc15369331c3f30017552b19ee2e2250848f6e"
SOURCES = "d816a027f196fc4fa25e17e3fa50815deac0e394"
TREE = "57dec8dc002a965c647f8d7acd4ffb459e7a31fc"
DATASET = "kheavey/gentoo-linker-corpus"
BASE = f"https://huggingface.co/datasets/{DATASET}/resolve/{RELEASE}/"
SOURCE_BASE = f"https://huggingface.co/datasets/{DATASET}-sources/resolve/{SOURCES}/"
DEBUG_SUM = "876bab7d06ef2fce7926f3aba5b2d2e71c2082cfd011a4db6039895c5640df5c"


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def fetch(url, path, digest=None):
    """Use a trusted scratch cache. Never invoke curl with user config."""
    if not path.exists():
        path.parent.mkdir(parents=True, exist_ok=True)
        with NamedTemporaryFile(dir=path.parent, delete=False) as tmp:
            try:
                subprocess.run(
                    [
                        "curl",
                        "-qfsSL",
                        "--proto",
                        "=https",
                        "--retry",
                        "2",
                        "--max-time",
                        "600",
                        url,
                    ],
                    stdout=tmp,
                    check=True,
                )
                Path(tmp.name).replace(path)
            finally:
                Path(tmp.name).unlink(missing_ok=True)
    if digest and sha(path) != digest:
        raise ValueError(f"bad SHA-256 for {path}")
    return path


def gap(release, debug, sources):
    candidates = {cpv for cpv in release if cpv.startswith("dev-python/")}
    done = {r["cpv"] for r in debug if r["build_ok"] and r["cases"] > 0}
    remaining = candidates - done
    missing = remaining - {r["cpv"] for r in sources}
    print(
        f"release={len(candidates)} debug={len(candidates - remaining)} "
        f"exact={len(remaining - missing)} gap={len(missing)}"
    )
    return sorted(missing)


def inputs(cache):
    index = fetch(
        f"https://huggingface.co/api/datasets/{DATASET}/revision/{RELEASE}",
        cache / "gentoo-linker-corpus.json",
    )
    paths = sorted(
        x["rfilename"]
        for x in json.loads(index.read_bytes())["siblings"]
        if x["rfilename"].startswith("gentoo-debug/")
        and x["rfilename"].endswith("/packages.parquet")
    )
    if len(paths) != 398 or any(".." in Path(p).parts for p in paths):
        raise ValueError("unexpected debug inventory")
    with ThreadPoolExecutor(8) as pool:
        files = list(pool.map(lambda p: fetch(BASE + p, cache / p), paths))
    sums = "".join(f"{name} {sha(path)}\n" for name, path in zip(paths, files))
    if hashlib.sha256(sums.encode()).hexdigest() != DEBUG_SUM:
        raise ValueError("debug shard digest mismatch")
    debug = [
        row
        for path in files
        for row in pq.read_table(path, columns=["cpv", "build_ok", "cases"]).to_pylist()
    ]
    inv = fetch(
        BASE + "invocations.parquet",
        cache / "invocations.parquet",
        "0034a69853a423494e2bcf6a69b27b3cbd75790d293f93db39f4fdecb870fbd5",
    )
    pkg = fetch(
        BASE + "packages.parquet",
        cache / "packages.parquet",
        "5a1cf236ec31604aab5a8f4d89249a40b5620f6223e36fd30e1b3c2541c05c51",
    )
    src = fetch(
        SOURCE_BASE + "sources.parquet",
        cache / "sources.parquet",
        "ced4198fb5053b630111b723e75ce6d7ec3384feeafb0659679c056392441e79",
    )
    sources = pq.read_table(src).to_pylist()
    targets = gap(pq.read_table(inv, columns=["cpv"])["cpv"].unique().to_pylist(), debug, sources)
    columns = ["cpv", "cp", "tree_commit", "restrict", "license", "use"]
    packages = {r["cpv"]: r for r in pq.read_table(pkg, columns=columns).to_pylist()}
    return [packages[k] for k in targets], {Path(r["file"]).name: r for r in sources}
