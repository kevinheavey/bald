"""Reconstruct the release byte-string dependency cone from a Bald capture.

The historical cohort excludes paths through four other failures on this
revision. A later run may still find additional blockers inside the cohort.
"""
import argparse
from collections import Counter
from graphlib import TopologicalSorter
import json
from pathlib import Path

from application import target_units
from verified import TARGET, completed, package

COMPETING = {"fearless_simd", "bald_parallel_write", "zlib_rs", "crc32fast"}


def cohort(deps, competing):
    if "bstr" not in deps or competing - deps.keys() or "bstr" in competing:
        raise ValueError("missing release blocker")
    if any(set(items) - deps.keys() for items in deps.values()):
        raise ValueError("incomplete byte dependency graph")
    causes = {}
    for name in TopologicalSorter(deps).static_order():
        causes[name] = ({name} & (competing | {"bstr"})).union(*(causes[k] for k in deps[name]))
    affected = {k for k, roots in causes.items() if "bstr" in roots}
    selected = {k for k in affected if causes[k] == {"bstr"}}
    leaves = selected - set().union(*(deps[k] for k in selected))
    return affected, selected, leaves


def read_capture(path):
    args = json.loads((path / "invocation.json").read_bytes())["args"]
    if args[:2] != ["reach", "bald"] or args[-1] != "--release" or any(s.startswith("-") for s in args[2:-1]):
        raise ValueError("expected a Bald release capture")
    manifest, read = completed(path, args)
    report = read("report.json")
    expected = report["expected_units"]
    if (not report["validated"] or report["target"] != TARGET or report["application"] != "bald"
            or report["flags"] != ["--release", "--bin", "bald"]
            or report["comparison"]["units"] != len(expected)):
        raise ValueError("incomplete application validation")
    graph = read("cargo-units.json")
    units = target_units(graph, expected)
    if not units["bstr"]["pkg_id"].endswith("#bstr@1.13.1") or units["bstr"]["features"] != ["alloc", "std"]:
        raise ValueError("unexpected byte provider")
    deps = {}
    for name, unit in units.items():
        children = [graph["units"][edge["index"]] for edge in unit["dependencies"]]
        deps[name] = {c["target"]["name"] for c in children if c["platform"] == TARGET and c["target"]["kind"] == ["lib"]}
    affected, selected, roots = cohort(deps, COMPETING)
    if (len(affected), len(selected), len(roots)) != (1031, 52, 22):
        raise ValueError("review the new release cohort")
    names = {n: "bstr" if n == "bstr" else Path(expected[n]["source"]).parents[1].name for n in selected}
    if any(n != key.replace("-", "_") for n, key in names.items()):
        raise ValueError("changed byte package names")
    plan = read("plan.json")
    if plan["action"] != "reach" or plan["cargo_flags"] != report["flags"] or plan["target"] != TARGET:
        raise ValueError("different translation selection")
    probes = None
    if "probes.json" in manifest["sha256"]:
        probes = read("probes.json")
        if set(probes) != set(report["labels"]):
            raise ValueError("incomplete reach probes")
    stages = {}
    for crate, key in sorted(names.items()):
        entry = plan["packages"].get(key)
        if entry is None:
            stages[key] = "outside request"
            continue
        if (entry["package_id"] != expected[crate]["package_id"] or entry["features"] != expected[crate]["features"]
                or entry["eligible"] != (key in report["labels"])
                or {n.replace("-", "_") for n in entry["dependencies"]} != deps[crate]):
            raise ValueError(f"unexpected selection for {key}")
        if not entry["eligible"]:
            stages[key] = "generation failure" if entry["blockers"] else "blocked before generation"
            continue
        if report["labels"][key] != entry["label"]:
            raise ValueError(f"changed label for {key}")
        package(entry["label"], crate)
        stages[key] = "generated without MIR evidence" if probes is None else probes[key]["stage"]
    return dict(affected=len(affected), cohort=len(selected), request=sorted(names[n] for n in roots),
                excluded_paths=sorted(COMPETING), totals=Counter(stages.values()), stages=stages)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path)
    parser.add_argument("--roots", action="store_true")
    options = parser.parse_args()
    result = read_capture(options.run.resolve(strict=True))
    print(" ".join(result["request"]) if options.roots else json.dumps(result, indent=2))
