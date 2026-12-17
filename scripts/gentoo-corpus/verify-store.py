#!/usr/bin/env python3
"""Check every store object against its name (sha256 of the decompressed
content). Verified names go to VERIFIED so a later run checks only new
objects; mismatches and unreadable files go to BAD.

    verify-store.py STORE OUTDIR [--workers N]
"""
import argparse
import hashlib
import os
import sys
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import zstandard


def check(path: str) -> tuple[str, str | None]:
    name = os.path.basename(path).removesuffix(".zst")
    h = hashlib.sha256()
    try:
        with open(path, "rb") as f, zstandard.ZstdDecompressor().stream_reader(f) as r:
            while chunk := r.read(1 << 20):
                h.update(chunk)
    except Exception as e:  # noqa: BLE001 - any read error is a finding
        return name, f"unreadable: {e}"
    digest = h.hexdigest()
    return name, None if digest == name else f"content sha256 {digest}"


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("store", type=Path)
    ap.add_argument("out", type=Path)
    ap.add_argument("--workers", type=int, default=8)
    args = ap.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    verified_path, bad_path = args.out / "verified.txt", args.out / "bad.txt"
    done = set(verified_path.read_text().split()) if verified_path.exists() else set()
    todo = [str(p) for p in args.store.rglob("*.zst") if p.name.removesuffix(".zst") not in done]
    print(f"{len(done)} already verified, {len(todo)} to check", flush=True)
    bad = 0
    with ProcessPoolExecutor(args.workers) as pool, open(verified_path, "a") as ok, open(bad_path, "a") as ko:
        for i, (name, problem) in enumerate(pool.map(check, todo, chunksize=256), 1):
            if problem:
                bad += 1
                ko.write(f"{name} {problem}\n")
                ko.flush()
            else:
                ok.write(name + "\n")
            if i % 50000 == 0:
                print(f"{i}/{len(todo)} checked, {bad} bad", flush=True)
    print(f"done: {len(todo)} checked, {bad} bad", flush=True)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
