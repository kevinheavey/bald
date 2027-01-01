"""Compare two complete reach bald --release captures, including failed surveys."""
from collections import Counter
from graphlib import TopologicalSorter
import json
from pathlib import Path
import re
import subprocess
import sys

from application import target_units
from verified import ROOT, TARGET, completed, package, tree_hash

PASS = "passed MIR"
BINDINGS = {"partial bindings", "native declarations"}
FAIL = {"generation", "interface", "mir"}
BLOCKED = {"blocked", "blocked before generation"}
TOOL_KEYS = ("bald_revision", "rustc", "cargo", "rattle_revision", "rattle_sha256")


def outcomes(plan, probes, coverage):
    """Recompute losses from the complete closure, including transitive failures."""
    packages, records = plan["packages"], coverage["packages"]
    for key, entry in packages.items():
        deps = entry["dependencies"]
        if (type(entry["eligible"]) is not bool or type(entry["external"]) is not bool
                or type(deps) is not list or len(deps) != len(set(deps)) or set(deps) - packages.keys()):
            raise ValueError(f"invalid package or dependency list for {key}")
    generated = {k for k, p in packages.items() if p["eligible"] is True}
    if (type(coverage["selected"]) is not int or type(coverage["generated"]) is not int
            or type(plan["eligible_count"]) is not int or packages.keys() != records.keys() or coverage["selected"] != len(packages)
            or probes.keys() != generated or coverage["generated"] != len(generated)
            or plan["eligible_count"] != len(generated)):
        raise ValueError("incomplete selection or generated subset")
    roots, passed, changed, manual, foreign = {}, set(), set(), set(), set()
    counts = {"workspace": Counter(), "external": Counter()}
    graph = {k: p["dependencies"] for k, p in packages.items()}
    for name in TopologicalSorter(graph).static_order():
        entry, record = packages[name], records[name]
        stage, kind = record["stage"], entry["classification"]
        if name in generated:
            if (stage != probes[name]["stage"] or entry["blockers"] or kind == "unsupported"
                    or stage not in BINDINGS | {"interface", "mir", "blocked", PASS}):
                raise ValueError(f"probe mismatch for {name}")
        elif kind != "unsupported" or stage != ("generation" if entry["blockers"] else "blocked before generation"):
            raise ValueError(f"missing generation result for {name}")
        if stage in BINDINGS or kind in BINDINGS:
            if (stage != kind or not entry["external"] or graph[name] or probes[name]["mir"] is not True
                    or probes[name]["label"] != entry["label"]):
                raise ValueError(f"invalid foreign provider {name}")
        causes = set().union(*(roots[d] for d in graph[name]))
        if stage in FAIL:
            causes.add(name)
        if (record["known_blockers"] != sorted(causes)
                or bool(causes) != (stage in FAIL | BLOCKED)):
            raise ValueError(f"inconsistent blocker evidence for {name}")
        roots[name] = causes
        counts["external" if entry["external"] else "workspace"][stage] += 1
        if stage == PASS:
            if probes[name] != {"stage": PASS}:
                raise ValueError(f"unexpected MIR success record for {name}")
            passed.add(name)
            if kind in ("experimental", "compatibility"):
                changed.add(name)
            elif kind == "manual":
                manual.add(name)
            elif kind != "identity":
                raise ValueError(f"unclassified pass for {name}")
            if any(t.get("classification") == "foreign" for t in entry["transformations"] or ()):
                foreign.add(name)
    totals = counts["workspace"] + counts["external"]
    bindings = sum(totals[k] for k in BINDINGS)
    binaries = sum(bool(packages[k].get("binaries")) for k in generated)
    progress = dict(generated_libraries=len(generated)-bindings-binaries, generated_bindings=bindings,
                    passed_mir=len(passed), workspace_passed=counts["workspace"][PASS],
                    external_passed=counts["external"][PASS], unchanged=len(passed-changed-manual),
                    automatic_rewrites=len(changed), manual=len(manual),
                    direct_failures=sum(totals[k] for k in FAIL),
                    dependency_blocked=sum(totals[k] for k in BLOCKED))
    if binaries:
        progress["generated_binaries"] = binaries
    # Early captures have the package table and totals but no progress rollup.
    rollup = coverage.get("progress", progress)
    if (rollup != progress or any(type(v) is not int for v in rollup.values()) or counts != coverage["totals"]
            or any(type(v) is not int for group in coverage["totals"].values() for v in group.values())
            or any(type(coverage[k.replace(" ", "_")]) is not int
                   or coverage[k.replace(" ", "_")] != totals[k] for k in BINDINGS)):
        raise ValueError("survey totals do not match package outcomes")
    return dict(passed=passed, manual=manual, foreign=foreign, stages=records, graph=graph,
                totals=counts, progress=progress, selected=len(packages))


def inputs(cargo, expected, packages):
    """Cross-check the target graph even for captures predating alias reporting."""
    targets = target_units(cargo, expected)
    if len(packages) != len(targets) or {k.replace("-", "_") for k in packages} != targets.keys():
        raise ValueError("different Cargo and translator selections")
    evidence = {}
    for key, entry in packages.items():
        name = key.replace("-", "_")
        unit = expected[name]
        deps, aliases = [], {}
        for edge in targets[name]["dependencies"]:
            dep = cargo["units"][edge["index"]]
            if dep["platform"] == TARGET and dep["target"]["kind"] == ["lib"]:
                crate = dep["target"]["name"]
                deps.append(crate)
                if edge["extern_crate_name"] != crate:
                    aliases[crate] = edge["extern_crate_name"]
        root = Path(unit["source"]).parent
        if (sorted(deps) != sorted(k.replace("-", "_") for k in entry["dependencies"])
                or entry["package_id"] != unit["package_id"] or entry["features"] != unit["features"]
                or entry.get("dependency_aliases", aliases) != aliases or unit.get("dependency_aliases", aliases) != aliases
                or type(entry["external"]) is not bool or root.is_symlink() or tree_hash(root) != unit["original_sha256"]):
            raise ValueError(f"changed Cargo input for {key}")
        evidence[key] = (entry["external"], unit["original_sha256"], aliases)
    return evidence


def build_records(scripts):
    # Cargo schedules host and target scripts independently. Completion
    # order may change, even for two builds of the same package. Retain
    # the order of all directives *inside* a build script.
    by_unit = {}
    for entry in scripts:
        key = (entry["package_id"], entry["target"])
        if (not isinstance(key[0], str) or not key[0] or type(key[1]) is not bool or key in by_unit):
            raise ValueError("ambiguous host or target build script")
        by_unit[key] = entry.copy()
    records = [by_unit[key] for key in sorted(by_unit)]
    return records, [entry.pop("stdout_sha256") for entry in records]


def capture(path):
    manifest, read = completed(path, ["reach", "bald", "--release"])
    # Include the helper and build reports in the integrity check, even
    # though helper packages never form part of the pass count.
    reports = {k: read(k) for k in manifest["sha256"]}
    survey, plan = reports["report.json"], reports["plan.json"]
    probes = reports["probes.json"]
    result = outcomes(plan, probes, reports["coverage.json"])
    packages = plan["packages"]
    if (survey["validated"] is not True or survey["application"] != "bald" or plan["action"] != "reach"
            or plan["roots"] != ["bald"] or survey["flags"] != ["--release", "--bin", "bald"]
            or survey["flags"] != plan["cargo_flags"] or plan["target"] != TARGET or survey["target"] != TARGET
            or survey["comparison"]["units"] != len(packages)
            or survey["labels"] != {key: packages[key]["label"] for key in probes}):
        raise ValueError("missing Rust validation, labels or release coverage")
    evidence = inputs(reports["cargo-units.json"], survey["expected_units"], packages)
    for key, label in survey["labels"].items():
        package(label, key.replace("-", "_"))
    tools = manifest["tools"]
    # A build script may print a different private path in each invocation.
    # Retain and disclose every digest difference separately.
    scripts, outputs = build_records(reports["cargo-build.json"]["scripts"])
    if not all(re.fullmatch("[0-9a-f]{64}", h) for h in [*outputs, tools["translator_sha256"], tools["rattle_sha256"]]):
        raise ValueError("missing build or compiler fingerprint")
    identity = dict(cargo=manifest["sha256"]["cargo-units.json"], tools={k: tools[k] for k in TOOL_KEYS},
                    sources=evidence, scripts=scripts, epoch=survey["source_date_epoch"])
    summary = dict(run=path.name, survey_status=manifest["status"], translator=tools["translator_sha256"],
                   bald_revision=tools["bald_revision"],
                   selected=result["selected"], progress=result["progress"], rust=survey["comparison"],
                   passes_with_foreign_edits=len(result["foreign"]), stages=result["totals"])
    return dict(**result, identity=identity, summary=summary, outputs=outputs)


def research_diff(repo, before, after):
    """Check both local commit objects against the production tree, without using the working tree."""
    def git(*args):
        return subprocess.check_output(["git", "--no-replace-objects", "-C", str(repo), *args],
                                       stderr=subprocess.PIPE)

    try:
        for revision in (before, after):
            if (not isinstance(revision, str) or not re.fullmatch(r"[0-9a-f]{40}", revision)
                    or git("cat-file", "-t", revision) != b"commit\n"):
                raise ValueError("expected a complete Bald commit ID")
        changes = git("diff-tree", "-r", "--no-renames", "--no-commit-id", "--name-only",
                      "--ignore-submodules=none", "-z", before, after, "--")
    except (OSError, subprocess.CalledProcessError) as exc:
        raise ValueError("cannot check both Bald revisions in the local repository") from exc
    paths = changes.split(b"\0")
    if paths.pop() != b"":
        raise ValueError("truncated Git diff")
    for path in paths:
        if not (path.startswith(b"scripts/rattle/") or re.fullmatch(rb"clanker-docs/rattle-[^/]+\.md", path)):
            raise ValueError(f"Bald source changed outside the research files: {path!r}")
    return len(paths)


def check_identity(first, second):
    if first == second:
        return 0
    left = first.get("tools", {}).get("bald_revision")
    right = second.get("tools", {}).get("bald_revision")
    if (not left or not right or left == right
            or {**first, "tools": {**first["tools"], "bald_revision": right}} != second):
        raise ValueError("different revision, toolchain, source, Cargo units or build directives")
    return research_diff(ROOT.parents[2], left, right)


def compare(old, new):
    paths = check_identity(old["identity"], new["identity"])
    before, after = old["passed"], new["passed"]
    changes = [dict(package_id=s["package_id"], target=s["target"])
               for s, a, b in zip(old["identity"]["scripts"], old["outputs"], new["outputs"], strict=True) if a != b]
    return dict(scope="Rattle MIR on the selected release graph. Separate checks cover execution and proofs.",
                changed_research_paths=paths,
                before=old["summary"], after=new["summary"], build_script_stdout_changed=changes,
                retained=len(before & after), gained=sorted(after-before),
                lost={k: new["stages"][k] for k in sorted(before-after)},
                previously_automatic_now_manual=sorted(before & (new["manual"] - old["manual"])),
                retained_with_new_foreign_edits=sorted(before & (new["foreign"] - old["foreign"])))


if __name__ == "__main__":
    first, second = sys.argv[1:]
    result = compare(capture(Path(first).resolve(strict=True)), capture(Path(second).resolve(strict=True)))
    print(json.dumps(result, sort_keys=True, indent=2))
    if result["lost"] or result["previously_automatic_now_manual"]:
        raise SystemExit("previously translated packages regressed")

