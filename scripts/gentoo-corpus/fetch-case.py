#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow>=17"]
# ///
"""Fetch Gentoo linker corpus cases over plain HTTPS, without an account.

    fetch-case.py --base https://huggingface.co/datasets/OWNER/gentoo-linker-corpus/resolve/REVISION \\
        --out DIR CASE_ID [CASE_ID...]
    fetch-case.py --base ... --out DIR --package dev-libs/libyaml

Downloads the Parquet indexes once (to DIR/index), then each needed object
with an HTTP range request into DIR/store/<sha256[:2]>/<sha256>.zst, checks
every object's SHA-256 after decompression, and writes one record per case to
DIR/cases/<case_id>.json in the format replay.py reads:

    replay.py --store DIR/store --linker ref --compare-bytes DIR/cases
    replay.py --store DIR/store --linker /path/to/bald DIR/cases

--base may also be a local directory holding a dataset checkout.

Cases with needs_base ran GCC's LTO (GNU ld with GCC's plugin running
lto-wrapper, lto1 and as): replaying them needs the corpus base root, which
--base-root DIR downloads (one object of a few GB) and unpacks into DIR:

    fetch-case.py --base ... --out DIR --base-root DIR/base CASE_ID...
    replay.py --store DIR/store --base DIR/base --linker ref --compare-bytes DIR/cases
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import time
import urllib.request
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import pyarrow.compute as pc
import pyarrow.parquet as pq

USER_AGENT = "gentoo-linker-corpus-fetch/1"


# Debug v2 uses a separate namespace for objects already in the pinned release.
# The relative path never controls the host, repository or release revision.
RELEASE_PACK_ROOT = (
    "https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/"
    "resolve/40f33a94d8b040ddd770db6f50aab95fea256127"
)


def get(base: str, rel: str, start: int | None = None, length: int | None = None) -> bytes:
    if rel.startswith("release/"):
        if not re.fullmatch(r"release/data/pack-[0-9]{5}\.tar", rel):
            raise ValueError("Invalid release pack path")
        base = RELEASE_PACK_ROOT
        rel = rel.removeprefix("release/")
    if not base.startswith(("http://", "https://")):
        with open(os.path.join(base, rel), "rb") as f:
            if start is not None:
                f.seek(start)
                return f.read(length)
            return f.read()
    req = urllib.request.Request(f"{base.rstrip('/')}/{rel}", headers={"User-Agent": USER_AGENT})
    if start is not None:
        req.add_header("Range", f"bytes={start}-{start + length - 1}")
    for attempt in range(6):
        try:
            with urllib.request.urlopen(req, timeout=120) as resp:
                data = resp.read()
            if start is not None and len(data) != length:
                raise OSError(f"short range read: {len(data)} of {length}")
            return data
        except OSError as e:
            if attempt == 5:
                raise
            delay = 2 ** attempt
            headers = getattr(e, "headers", None)
            if getattr(e, "code", None) == 429 and headers is not None:
                # RateLimit: "...;r=0;t=SECONDS" (seconds until the window resets)
                for part in (headers.get("RateLimit") or "").split(";"):
                    if part.strip().startswith("t="):
                        delay = max(delay, int(part.strip()[2:]) + 1)
            print(f"retrying {rel} in {delay}s: {e}", file=sys.stderr)
            time.sleep(delay)
    raise AssertionError


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--base", required=True)
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--package", help="fetch every case of this category/package")
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--max-gap", type=int, default=4 << 20, help="merge ranges separated by at most this many bytes")
    ap.add_argument("--max-span", type=int, default=64 << 20, help="largest single range request")
    ap.add_argument("--base-root", type=Path,
                    help="also download the base root into this directory (for needs_base cases)")
    ap.add_argument("case_ids", nargs="*")
    args = ap.parse_args()
    idx = args.out / "index"
    idx.mkdir(parents=True, exist_ok=True)
    for name in ("invocations.parquet", "objects.parquet", "root-symlinks.json", "SHA256SUMS"):
        if not (idx / name).exists():
            (idx / name).write_bytes(get(args.base, name))
    sums = dict(reversed(line.split("  ", 1)) for line in (idx / "SHA256SUMS").read_text().splitlines() if line)
    for name in ("invocations.parquet", "objects.parquet", "root-symlinks.json"):
        digest = hashlib.sha256((idx / name).read_bytes()).hexdigest()
        if sums.get(name) != digest:
            raise SystemExit(f"{name}: checksum mismatch with SHA256SUMS")

    inv = pq.read_table(idx / "invocations.parquet")
    if args.package:
        inv = inv.filter(pc.equal(inv["cp"], args.package))
    if args.case_ids:
        inv = inv.filter(pc.is_in(inv["case_id"], value_set=__import__("pyarrow").array(args.case_ids)))
    cases = inv.to_pylist()
    if not cases:
        raise SystemExit("no matching cases")
    objects = {o["sha256"]: o for o in pq.read_table(idx / "objects.parquet").to_pylist()}

    needed = sorted({i["sha256"] for c in cases for i in c["inputs"]})
    store = args.out / "store"

    # Anonymous Hub downloads allow a few thousand /resolve/ requests per
    # five minutes, so merge nearby objects in the same pack into one range.
    todo = [objects[d] for d in needed
            if not (store / d[:2] / f"{d}.zst").exists()]
    todo.sort(key=lambda o: (o["pack"], o["offset"]))
    spans: list[list[dict]] = []
    for o in todo:
        last = spans[-1][-1] if spans else None
        if (last is not None and last["pack"] == o["pack"]
                and o["offset"] - (last["offset"] + last["stored_size"]) <= args.max_gap
                and o["offset"] + o["stored_size"] - spans[-1][0]["offset"] <= args.max_span):
            spans[-1].append(o)
        else:
            spans.append([o])

    def fetch(span: list[dict]) -> None:
        start = span[0]["offset"]
        end = span[-1]["offset"] + span[-1]["stored_size"]
        data = get(args.base, span[0]["pack"], start, end - start)
        for o in span:
            blob = data[o["offset"] - start : o["offset"] - start + o["stored_size"]]
            raw = subprocess.run(["zstd", "-q", "-d", "-c"], input=blob, capture_output=True,
                                 check=True).stdout
            digest = o["sha256"]
            if hashlib.sha256(raw).hexdigest() != digest:
                raise SystemExit(f"object {digest} failed verification")
            dest = store / digest[:2] / f"{digest}.zst"
            dest.parent.mkdir(parents=True, exist_ok=True)
            tmp = dest.with_suffix(".tmp")
            tmp.write_bytes(blob)
            tmp.replace(dest)

    with ThreadPoolExecutor(args.jobs) as pool:
        list(pool.map(fetch, spans))
    print(f"{len(todo)} objects in {len(spans)} range requests", file=sys.stderr)

    root_links = json.loads((idx / "root-symlinks.json").read_text())
    out_cases = args.out / "cases"
    out_cases.mkdir(exist_ok=True)
    for c in cases:
        def entry(i: dict) -> dict:
            e = {"path": i["path"], "sha256": i["sha256"], "size": i["size"]}
            if i["real_path"]:
                e["real"] = i["real_path"]
            links = json.loads(i["symlinks"])
            if links:
                e["symlinks"] = links
            return e
        record = {
            "case_id": c["case_id"], "cp": c["cp"], "cpv": c["cpv"], "role": c["role"],
            "argv0": c["argv0"], "args": c["args"], "cwd": c["cwd"], "flavor": c["flavor"],
            "exit": c["exit"], "output": c["output"], "output_sha256": c["output_sha256"],
            "stderr": c["stderr"],
            "inputs": [entry(i) for i in c["inputs"] if not i["response_file"]],
            "response_files": [entry(i) for i in c["inputs"] if i["response_file"]],
            "depfile": True,
            "root_symlinks": root_links,
            "env": json.loads(c.get("env") or "{}"),
            "needs_base": bool(c.get("needs_base")),
        }
        (out_cases / f"{c['case_id']}.json").write_text(json.dumps(record) + "\n")
    print(f"{len(cases)} cases, {len(needed)} objects in {args.out}")
    lto = sum(1 for c in cases if c.get("needs_base"))
    if args.base_root:
        fetch_base_root(args, idx, sums, objects)
    elif lto:
        print(f"{lto} cases ran GCC's LTO and need the base root: rerun with --base-root DIR "
              "and pass replay.py --base DIR", file=sys.stderr)
    return 0


def fetch_base_root(args, idx: Path, sums: dict[str, str], objects: dict[str, dict]) -> None:
    """Unpack the base root (runtime.parquet's base_sha256 object) into
    --base-root, checking its SHA-256."""
    if (args.base_root / "usr").is_dir():
        print(f"{args.base_root} already holds a root", file=sys.stderr)
        return
    if not (idx / "runtime.parquet").exists():
        (idx / "runtime.parquet").write_bytes(get(args.base, "runtime.parquet"))
    if sums.get("runtime.parquet") != hashlib.sha256((idx / "runtime.parquet").read_bytes()).hexdigest():
        raise SystemExit("runtime.parquet: checksum mismatch with SHA256SUMS")
    digests = set(pq.read_table(idx / "runtime.parquet", columns=["base_sha256"])["base_sha256"].to_pylist())
    if len(digests) != 1:
        raise SystemExit(f"expected one base root in runtime.parquet, found {len(digests)}")
    o = objects[digests.pop()]
    args.base_root.mkdir(parents=True, exist_ok=True)
    tar = args.base_root.with_name(args.base_root.name + ".tar")
    with open(tar, "wb") as out:
        subprocess.run(["zstd", "-q", "-d", "-c"], input=get(args.base, o["pack"], o["offset"], o["stored_size"]),
                       stdout=out, check=True)
    h = hashlib.sha256()
    with open(tar, "rb") as f:
        while chunk := f.read(1 << 20):
            h.update(chunk)
    if h.hexdigest() != o["sha256"]:
        tar.unlink()
        raise SystemExit("base root object failed verification")
    owner = ["--numeric-owner", "-p"] if os.geteuid() == 0 else ["--no-same-owner"]
    subprocess.run(["tar", "-xf", str(tar), *owner, "-C", str(args.base_root)], check=True)
    tar.unlink()
    print(f"base root in {args.base_root}", file=sys.stderr)


if __name__ == "__main__":
    sys.exit(main())
