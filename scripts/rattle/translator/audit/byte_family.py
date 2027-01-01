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


def dependency_order(deps):
    # TopologicalSorter accepts a missing key as a leaf. A capture must
    # describe that leaf explicitly or our proposed request can omit it.
    if any(set(items) - deps.keys() for items in deps.values()):
        raise ValueError("incomplete byte dependency graph")
    return TopologicalSorter(deps).static_order()


def request_roots(deps, targets):
    """Drop targets already covered by another target's transitive inputs."""
    if targets - deps.keys():
        raise ValueError("missing byte request target")
    covered = set()
    for name in reversed(tuple(dependency_order(deps))):
        if name in targets or name in covered:
            covered.update(deps[name])
    return targets - covered


def cohort(deps, competing):
    if "bstr" not in deps or competing - deps.keys() or "bstr" in competing:
        raise ValueError("missing release blocker")
    causes = {}
    for name in dependency_order(deps):
        causes[name] = ({name} & (competing | {"bstr"})).union(*(causes[k] for k in deps[name]))
    affected = {k for k, roots in causes.items() if "bstr" in roots}
    selected = {k for k in affected if causes[k] == {"bstr"}}
    return affected, selected, request_roots(deps, selected)


def evidence(entries, probes):
    """Trace blocked clients to the failures observed in this run.

    A binding can provide MIR to its caller without translating all the
    code in the dependency. A run that stopped before the probe supplies
    generation evidence only, even if every source tree is present.
    """
    deps = {name: set(entry["dependencies"]) for name, entry in entries.items()}
    generated = {name for name, entry in entries.items() if entry["eligible"]}
    if any(libs - entries.keys() for libs in deps.values()):
        raise ValueError("missing dependency from translation plan")
    if probes is not None and probes.keys() != generated:
        raise ValueError("probe coverage differs from generation")
    stages = {}
    causes = {}
    accepted = set()
    for name in TopologicalSorter(deps).static_order():
        entry = entries[name]
        if (type(entry["eligible"]) is not bool or entry["eligible"] != bool(entry["label"])
                or list(entry["blocked_by"]) != sorted(deps[name] - generated)):
            raise ValueError(f"inconsistent generation for {name}")
        inherited = set().union(*(causes[lib] for lib in deps[name]))
        causes[name] = inherited
        if name not in generated:
            if entry["blockers"]:
                stages[name] = "generation failure"
                causes[name].add(name)
            elif inherited:
                stages[name] = "blocked before generation"
            else:
                raise ValueError(f"unexplained generation failure for {name}")
            continue
        if entry["blockers"] or entry["blocked_by"]:
            raise ValueError(f"inconsistent generation for {name}")
        if probes is None:
            stages[name] = "generated without MIR evidence"
            continue
        item = probes[name]
        stage = item["stage"]
        unavailable = deps[name] - accepted
        if unavailable:
            if item != {"stage": "blocked", "dependencies": sorted(unavailable)}:
                raise ValueError(f"unchecked MIR dependency of {name}")
            stages[name] = "blocked before MIR"
        elif stage in ("interface", "mir") and item.get("label") == entry["label"]:
            stages[name] = {"interface": "interface failure", "mir": "MIR failure"}[stage]
            causes[name].add(name)
        else:
            kind = entry["classification"]
            expected = (dict(stage=kind, label=entry["label"], mir=True)
                        if kind in ("native declarations", "partial bindings") else {"stage": "passed MIR"})
            if item != expected:
                raise ValueError(f"unexpected probe result for {name}")
            stages[name] = stage
            accepted.add(name)
    return stages, causes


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
    direct = {name for name, libs in deps.items() if "bstr" in libs}
    if len(direct) != 47:
        raise ValueError("review direct byte-string clients")
    names = {n: "bstr" if n == "bstr" else Path(expected[n]["source"]).parents[1].name for n in selected | direct}
    if any(n != key.replace("-", "_") for n, key in names.items()):
        raise ValueError("changed byte package names")
    plan = read("plan.json")
    if (plan["action"] != "reach" or plan["cargo_flags"] != report["flags"] or plan["target"] != TARGET
            or plan["scope"] != dict(application="bald", report="report.json", reusable_libraries=False)
            or {n: e["label"] for n, e in plan["packages"].items() if e["eligible"]} != report["labels"]):
        raise ValueError("different translation selection")
    probes = None
    if "probes.json" in manifest["sha256"]:
        probes = read("probes.json")
        if set(probes) != set(report["labels"]):
            raise ValueError("incomplete reach probes")
    stages, causes = evidence(plan["packages"], probes)
    visited = {}
    for crate, key in sorted(names.items()):
        entry = plan["packages"].get(key)
        if entry is None:
            visited[key] = "outside request"
            continue
        if (entry["package_id"] != expected[crate]["package_id"] or entry["features"] != expected[crate]["features"]
                or entry["eligible"] != (key in report["labels"])
                or {n.replace("-", "_") for n in entry["dependencies"]} != deps[crate]):
            raise ValueError(f"unexpected selection for {key}")
        if entry["cargo_profile"] != expected[crate]["profile"]:
            raise ValueError(f"changed Cargo profile for {key}")
        if entry["eligible"]:
            package(entry["label"], crate)
        visited[key] = stages[key]
    cohort_stages = {names[n]: visited[names[n]] for n in sorted(selected)}
    direct_stages = {names[n]: visited[names[n]] for n in sorted(direct)}
    stops = {k: sorted(causes[k]) for k in visited if causes.get(k)}
    combined = request_roots(deps, selected | direct)
    return dict(affected=len(affected), cohort=len(selected), request=sorted(names[n] for n in roots),
                combined_request=sorted(names[n] for n in combined),
                excluded_paths=sorted(COMPETING), totals=Counter(cohort_stages.values()), stages=cohort_stages,
                direct_totals=Counter(direct_stages.values()), direct=direct_stages, blockers=stops)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path)
    requests = parser.add_mutually_exclusive_group()
    requests.add_argument("--roots", action="store_true", help="request the sole-blocker cohort")
    requests.add_argument("--combined-roots", action="store_true",
                          help="request the cohort and all direct importers including overlapping blockers")
    options = parser.parse_args()
    result = read_capture(options.run.resolve(strict=True))
    if options.roots or options.combined_roots:
        print(" ".join(result["combined_request" if options.combined_roots else "request"]))
    else:
        print(json.dumps(result, indent=2))
