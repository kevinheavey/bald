"""Summarize survey.json from survey.py (same current directory)."""

import csv
import json
from collections import Counter
from pathlib import Path

rows = json.loads(Path("survey.json").read_text())


def closure(start):
    todo = list(start)
    seen = set()
    while todo:
        name = todo.pop()
        if name not in seen:
            seen.add(name)
            todo.extend(rows.get(name, {}).get("deps", []))
    return seen


def describe(title, names):
    src = [rows[n] for n in names if n in rows]
    print(
        title,
        len(src),
        "packages",
        sum(r["lines"] for r in src),
        "lines",
        sum(r["bytes"] for r in src),
        "bytes",
        sum(r["files"] for r in src),
        "files",
    )
    print(Counter(r.get("status", "untested") for r in src))
    print(Counter(f for r in src for f in r["flags"]))
    print(
        "build scripts",
        sum(r["build"] for r in src),
        "feature tables",
        sum(r["features"] for r in src),
    )
    print(
        "external",
        Counter(d for r in src for d in r["deps"] if d not in rows).most_common(10),
    )
    print("direct external", sum(bool(set(r["deps"]) - rows.keys()) for r in src))


describe("all", rows)
link = closure(["bald", "bald-elf", "bald-macho", "bald-pe", "bald-wasm"])
describe("linkers", link)
for status in ("passed MIR", "interface failed", "mir failed"):
    describe(status, [n for n, r in rows.items() if r.get("status") == status])
for name in ["bald", "bald-elf", "bald-macho", "bald-pe", "bald-wasm"]:
    c = closure([name])
    print(name, len(c & rows.keys()), "local", len(c - rows.keys()), "external")
for n, r in rows.items():
    if "error" in r:
        print(n, r["error"].strip().splitlines()[0][:135])

# Count potential coverage of deterministic adapters, before compiler checks.
reachable = {n: closure([n]) for n in rows}
allowed = set()
for dep in [None, "anyhow", "rustc-hash", "rayon", "hashbrown", "bytemuck"]:
    if dep:
        allowed.add(dep)
    print(
        "outside deps within",
        sorted(allowed),
        sum(not (s - rows.keys() - allowed) for s in reachable.values()),
    )
for dep in [
    "bald-arithmetic",
    "bald-aarch64-encoding",
    "bald-elf-relr",
    "bald-global-name",
    "bald-par",
]:
    print("closures containing", dep, sum(dep in s for s in reachable.values()))

with Path("probes.csv").open("w", newline="") as output:
    table = csv.writer(output, lineterminator="\n")
    table.writerow(
        ["package", "source_lines", "dependencies", "stage", "first_diagnostic"]
    )
    for name, row in rows.items():
        if "status" in row:
            table.writerow(
                [
                    name,
                    row["lines"],
                    " ".join(row["deps"]),
                    row["status"],
                    row.get("error", "").partition("\n")[0],
                ]
            )
