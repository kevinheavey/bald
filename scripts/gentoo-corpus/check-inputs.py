#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = ["zstandard"]
# ///
"""List the packages that relink.py could not check in full.

    check-inputs.py --source RESULTS=STORE ... [--packages-file built.txt] > missing.txt

Sources are given as for relink.py. A package is listed when no source has a
build of it that finished, or when an input of one of its links is not in the
store. Having some records is not enough: a build that stops halfway leaves
the records of the links it got to. The list can go to `rebuild.py inputs
--packages-file`. Reasons and totals go to stderr.

--packages-file names the packages to check. Without it, every package in the
sources is checked, except those that no build of ours ever finished.

This looks only for the presence of each input. verify-store.py checks the
contents.
"""

import argparse
import collections
import json
import sys
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

from relink import finished, link_files, read_records, sources


def check(job: tuple[str, Path, Path]) -> tuple[str, int, int]:
    """(package, links, links with an input that is not saved)"""
    cp, package, store = job
    links = incomplete = 0
    present: dict[str, bool] = {}
    for path in link_files(package):
        if path.is_dir():
            records = (json.loads(p.read_text(errors="surrogateescape")) for p in path.glob("*.json"))
        else:
            records = read_records(path)
        for record in records:
            links += 1
            for entry in record.get("inputs", []) + record.get("response_files", []):
                digest = entry.get("sha256")
                if digest is None:
                    # A failed link may name files that do not exist.
                    saved = record["exit"] != 0 or "/dev/null" in (entry.get("path"), entry.get("real"))
                else:
                    if digest not in present:
                        present[digest] = (store / digest[:2] / f"{digest}.zst").exists()
                    saved = present[digest]
                if not saved:
                    incomplete += 1
                    break
    return cp, links, incomplete


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--source", action="append", required=True, metavar="RESULTS=STORE")
    ap.add_argument("--packages-file", type=Path)
    ap.add_argument("--workers", type=int)
    args = ap.parse_args()
    packages = sources(ap, args.source)
    wanted = args.packages_file.read_text().split() if args.packages_file else sorted(packages)
    jobs, missing = [], {}
    for cp in wanted:
        done = [p for p in packages.get(cp, []) if finished(p[0])]
        if done:
            jobs.append((cp, *done[-1]))
        elif args.packages_file:
            missing[cp] = "no finished build" if cp in packages else "not in any source"
    totals = collections.Counter()
    with ProcessPoolExecutor(args.workers) as pool:
        for cp, links, incomplete in pool.map(check, jobs, chunksize=8):
            totals.update(packages=1, links=links, incomplete=incomplete)
            if incomplete:
                missing[cp] = f"{incomplete} of {links} links lack an input"
            elif args.packages_file and not links:
                missing[cp] = "no links"
    for cp, reason in sorted(missing.items()):
        print(cp)
        print(f"{cp}: {reason}", file=sys.stderr)
    print(f"{totals['packages']} packages with {totals['links']} links checked, {len(missing)} listed", file=sys.stderr)
    return 1 if missing else 0


if __name__ == "__main__":
    sys.exit(main())
