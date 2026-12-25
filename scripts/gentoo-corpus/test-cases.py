#!/usr/bin/env python3
"""Lay out the reference arm of package test runs as a results tree.

run-tests.py's reference arm links each package with USE=test, which builds
test programs the full run never linked; its inputs are in the corpus store
and its records/installed.json give the input owners. This writes

    OUT/pkgs/<cat__pn>/done.json   (origin "test-build")
    OUT/pkgs/<cat__pn>/records  -> TESTS/pkgs/<cat__pn>/ref

for every package whose reference arm built and recorded its owners, so
replay-results.sh and build-dataset.py treat it like the full run's results.

    test-cases.py TESTS OUT
"""

import json
import os
import sys
from pathlib import Path


def main() -> int:
    tests, out = Path(sys.argv[1]).resolve(), Path(sys.argv[2])
    n = 0
    for result in sorted((tests / "pkgs").glob("*/result.json")):
        r = json.loads(result.read_text())
        ref = result.parent / "ref"
        mode = r.get("mode")
        if (r.get("ref") or {}).get("build_exit") != 0 or not (ref / "installed.json").exists():
            continue
        if not any((ref / f"links-{mode}").glob("*.json")):
            continue
        pkg = out / "pkgs" / result.parent.name
        pkg.mkdir(parents=True, exist_ok=True)
        if not (pkg / "records").is_symlink():
            os.symlink(ref, pkg / "records")
        done = {"cp": r["cp"], "cpv": r["cpv"], "keyword": r["keyword"], "origin": "test-build",
                "deps_exit": 0, "lld_exit": 0 if mode == "lld" else None,
                "bfd_exit": 0 if mode == "bfd" else None, "seconds": r["ref"].get("seconds"),
                f"links_{mode}": r["ref"].get("links")}
        (pkg / "done.json").write_text(json.dumps(done) + "\n")
        n += 1
    print(f"{n} packages")
    return 0


if __name__ == "__main__":
    sys.exit(main())
