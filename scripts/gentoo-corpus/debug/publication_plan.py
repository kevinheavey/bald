#!/usr/bin/env python3
"""Print a read-only publication manifest for one reviewed recovery shard.

Preflight requires --expected-upstream (current public main SHA). After a
separate publication, repeat with --published (immutable resulting SHA)
instead. Use the same trusted --manifest-sha256 and read-only shard snapshot.
Both modes require pinned sources.parquet and objects.parquet from validate.PINS.
--index-root optionally supplies existing gentoo-debug/**/invocations.parquet
files relative to a dataset checkout. Every index is checked against Hub LFS.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import io
import json
import os
from pathlib import Path
import re
import sys
from urllib.parse import quote
from urllib.request import urlopen

import pyarrow.parquet as pq

import validate as v

DATASET = "kheavey/gentoo-linker-corpus"
API = f"https://huggingface.co/api/datasets/{DATASET}"


def local_files(root, expected, sources, objects):
    """Bind every output row to the reviewed sums, including the sums themselves."""
    v.digest(expected)
    counts = v.validate(root, expected, sources, objects)
    v.require((root / "summary.json").is_file(), "publishable summary required")
    notices = set()
    for row in v.table(root, "licenses"):
        notices.add(row["cpv"].replace("/", "__") + ".txt")
        for token in row["license"].split():
            if token not in ("||", "(", ")") and not token.endswith("?"):
                notices.add((token if token.endswith("++") else token.removesuffix("+")) + ".txt")

    for directory, dirs, names in os.walk(root, onerror=v.raise_error):
        allowed = {"tools", "data", "build", "notices"} if Path(directory) == root else set()
        v.require(set(dirs) <= allowed, "unexpected directory")
        for name in names:
            path = Path(directory) / name
            v.require(path.stat().st_nlink == 1, "hard-linked file")
            if path.parent == root / "notices":
                v.require(name in notices and re.fullmatch(r"[A-Za-z0-9_+][A-Za-z0-9_.+-]*", name),
                          "unexpected notice")

    raw = (root / "SHA256SUMS").read_bytes()
    v.require(hashlib.sha256(raw).hexdigest() == expected, "changed SHA256SUMS")
    sums = v.unique((name, sha) for sha, name in
                    (line.split("  ", 1) for line in raw.decode().splitlines()))
    sums["SHA256SUMS"] = expected
    files = {name: dict(size=(root / name).stat().st_size, sha256=sha)
             for name, sha in sorted(sums.items())}
    return counts, files


def metadata(url):
    with urlopen(url, timeout=120) as response:
        return v.parse(response.read())


def snapshot(revision):
    info = metadata(f"{API}/revision/{revision}?blobs=true")
    v.require(info["id"] == DATASET and info["sha"] == revision
              and info["private"] is False and info["gated"] is False, "wrong public snapshot")
    return v.unique((row["rfilename"], row) for row in info["siblings"])


def check_head(expected):
    v.require(metadata(API + "/revision/main?expand=sha")["sha"] == expected,
              "upstream main changed")


def fetch(revision, path):
    url = f"https://huggingface.co/datasets/{DATASET}/resolve/{revision}/{quote(path)}"
    return urlopen(url, timeout=120)


def check_indexes(entries, revision, index_root, prefix, cpvs, cases):
    indexes = {p: row for p, row in entries.items()
               if p.startswith("gentoo-debug/") and p.endswith("/invocations.parquet")}
    v.require(indexes, "missing debug indexes")

    def check(path):
        v.require(all(part not in ("", ".", "..") for part in path.split("/"))
                  and "\\" not in path, "unsafe index path")
        row = indexes[path]
        with ((index_root / path).open("rb") if index_root else fetch(revision, path)) as stream:
            data = stream.read()
        v.require(len(data) == row["size"] and hashlib.sha256(data).hexdigest() == row["lfs"]["sha256"],
                  f"bad index digest {path}")
        rows = pq.ParquetFile(io.BytesIO(data)).read(columns=["cpv", "case_id"]).to_pylist()
        v.require(rows, f"empty index {path}")
        for item in rows:
            cpv, case = item["cpv"], item["case_id"]
            v.require(v.string(cpv) and re.fullmatch("[0-9a-f]{24}", case), "invalid index identity")
            v.require(cpv not in cpvs, f"CPV collision {cpv} in {path}")
            v.require(case not in cases, f"case collision {case} in {path}")

    others = sorted(set(indexes) - {prefix + "/invocations.parquet"})
    with ThreadPoolExecutor(max_workers=6) as pool:
        list(pool.map(check, others))
    return len(others)


def check_destination(entries, revision, prefix, files, published):
    v.require(not any(str(p) in entries for p in (Path(prefix), *Path(prefix).parents)),
              "destination blocked by file")
    remote = {name for name in entries if name.startswith(prefix + "/")}
    if not published:
        v.require(not remote, "destination occupied")
        return
    v.require(remote == files.keys(), "remote file set mismatch")
    for path, row in files.items():
        v.require(entries[path]["size"] == row["size"], f"remote size mismatch {path}")
        with fetch(revision, path) as stream:
            sha = hashlib.file_digest(stream, "sha256").hexdigest()
        v.require(sha == row["sha256"], f"remote digest mismatch {path}")


def plan(args):
    revision = args.published or args.expected_upstream
    published = args.published is not None
    v.require(re.fullmatch("[a-f0-9]{40}", revision), "full dataset commit required")
    prefix = args.destination
    v.require(re.fullmatch(r"gentoo-debug/recovery-[0-9]{8}(?:-[a-z0-9]+)*/w[0-9]{3}/part-[0-9]{2}",
                           prefix), "invalid recovery destination")
    root = args.shard
    counts, local = local_files(root, args.manifest_sha256, args.release_sources, args.release_objects)
    cpvs = sorted(row["cpv"] for row in v.table(root, "packages"))
    cases = sorted(row["case_id"] for row in v.table(root, "invocations"))
    files = {f"{prefix}/{name}": row for name, row in local.items()}
    if not published:
        check_head(revision)
    entries = snapshot(revision)
    check_destination(entries, revision, prefix, files, published)
    checked = check_indexes(entries, revision, args.index_root, prefix, set(cpvs), set(cases))
    if not published:
        check_head(revision)
    return dict(dataset=DATASET, revision=revision, destination=prefix,
                mode="verified" if published else "preflight", sources_revision=v.PINS["sources"],
                counts=counts, cpvs=cpvs, case_ids=cases, other_indexes=checked,
                total_bytes=sum(row["size"] for row in files.values()), files=files)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("shard", type=Path)
    parser.add_argument("destination")
    parser.add_argument("--manifest-sha256", required=True)
    parser.add_argument("--release-sources", type=Path, required=True)
    parser.add_argument("--release-objects", type=Path, required=True)
    parser.add_argument("--index-root", type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--expected-upstream")
    mode.add_argument("--published")
    try:
        result = plan(parser.parse_args())
    except Exception as exc:
        print(f"publication check failed: {exc}", file=sys.stderr)
        return 1
    print(json.dumps(result, sort_keys=True, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
