"""Reassemble one architecture's filtered CI runs in normal grid order."""

import json
import sys
from pathlib import Path

import grid


def merge(arch, directories):
    expected = [cell["id"] for cell in grid.cells_module(arch).enumerate_cells()]
    rows = {}
    parts = []
    provenance = None
    for directory in directories:
        meta = json.loads((directory / f"{arch}.meta.json").read_text())
        part = {k: meta.pop(k) for k in ("filter", "cells", "jobs", "seconds")}
        if meta["arch"] != arch or meta["options"] != "none" or not meta.pop("partial", False):
            sys.exit(f"{directory}: expected a partial {arch} grid")
        if provenance is not None and meta != provenance:
            sys.exit(f"{directory}: grid inputs or tool versions differ between workers")
        provenance = meta
        with (directory / f"{arch}.jsonl").open() as stream:
            count = 0
            for line in stream:
                cell = json.loads(line)["id"]
                if cell in rows:
                    sys.exit(f"{directory}: duplicate grid case {cell}")
                rows[cell] = line
                count += 1
        if count != part["cells"]:
            sys.exit(f"{directory}: expected {part['cells']} cases, found {count}")
        parts.append(part)

    missing = set(expected) - rows.keys()
    extra = rows.keys() - set(expected)
    if missing or extra:
        sys.exit(f"{arch}: {len(missing)} missing and {len(extra)} unexpected cases")
    results = Path(grid.RESULTS)
    with (results / f"{arch}.jsonl").open("w") as out:
        out.writelines(rows[cell] for cell in expected)
    # The workers ran concurrently. Keep each worker's timing alongside the
    # longest sweep and total number of available case slots.
    meta = dict(provenance, cells=len(rows), filter=None, parts=parts,
                seconds=max(p["seconds"] for p in parts), jobs=sum(p["jobs"] for p in parts))
    (results / f"{arch}.meta.json").write_text(json.dumps(meta, indent=1))


if __name__ == "__main__":
    merge(sys.argv[1], map(Path, sys.argv[2:]))
