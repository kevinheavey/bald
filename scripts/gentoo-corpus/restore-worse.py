#!/usr/bin/env python3
"""After a backfill pass, put back the previous result of each package whose
new attempt is worse: it failed where the old one built, or captured fewer
links. The new attempt moves to SUPERSEDED-rejected/.

    restore-worse.py RESULTS LIST SUPERSEDED [--dry-run]
"""
import argparse
import json
import shutil
from pathlib import Path


def outcome(d: Path):
    try:
        j = json.loads((d / "done.json").read_text())
    except (OSError, ValueError):
        return None
    return (j.get("links_lld") or 0) + (j.get("links_bfd") or 0), j.get("lld_exit") == 0 or j.get("bfd_exit") == 0


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("results", type=Path)
    ap.add_argument("list", type=Path)
    ap.add_argument("superseded")
    ap.add_argument("--dry-run", action="store_true")
    args = ap.parse_args()
    pkgs, old_dir = args.results / "pkgs", args.results / args.superseded
    rejected = args.results / f"{args.superseded}-rejected"
    for cp in args.list.read_text().split():
        slug = cp.replace("/", "__", 1)
        new, old = outcome(pkgs / slug), outcome(old_dir / slug)
        if old is None or (rejected / slug).exists():
            continue
        if new is None or (old[1] and not new[1]) or new[0] < old[0]:
            print(f"restore {cp}: old {old} new {new}")
            if args.dry_run:
                continue
            rejected.mkdir(exist_ok=True)
            if (pkgs / slug).exists():
                shutil.move(pkgs / slug, rejected / slug)
            shutil.move(old_dir / slug, pkgs / slug)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
