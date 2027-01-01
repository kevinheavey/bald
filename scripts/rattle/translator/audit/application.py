"""Independently check named library closures from a complete release survey."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re

import binding_usage
from verified import TARGET, completed, package, report as checked_report, tree_hash


def target_units(cargo, expected, application="bald"):
    """Follow Cargo's selected target edges from the actual binary."""
    units = cargo["units"]

    def unit(index):
        if type(index) is not int or not 0 <= index < len(units):
            raise ValueError("bad Cargo unit index")
        return units[index]

    root, = cargo["roots"]
    target = unit(root)["target"]
    if cargo["version"] != 1 or target["name"] != application or target["kind"] != ["bin"]:
        raise ValueError("unexpected Cargo application root")
    pending = [root]
    visited = set()
    found = {}
    while pending:
        ix = pending.pop()
        if ix in visited:
            continue
        visited.add(ix)
        lib = unit(ix)
        if lib["platform"] != TARGET:
            raise ValueError("unexpected Cargo application platform")
        pending.extend(e["index"] for e in lib["dependencies"] if unit(e["index"])["platform"] == TARGET)
        target = lib["target"]
        if target["kind"] == ["custom-build"]:
            continue
        name = target["name"].replace("-", "_") if ix == root else target["name"]
        record = expected.get(name)
        if (not record or name in found or target["kind"] != (["bin"] if ix == root else ["lib"])
                or lib["mode"] != "build" or record["kind"] != target["kind"]
                or lib["pkg_id"] != record["package_id"] or target["src_path"] != record["source"]
                or lib["features"] != record["features"] or lib["profile"] != record["profile"]):
            raise ValueError(f"changed Cargo unit {name}")
        found[name] = lib
    if found.keys() != expected.keys() or visited != {i for i, u in enumerate(units) if u["platform"] == TARGET}:
        raise ValueError("disconnected target units")
    return found


def _script_host(units, library, edge, run):
    """Cargo attaches the execution of a package's own build script to its library."""
    if (run["mode"] != "run-custom-build" or run["pkg_id"] != library["pkg_id"]
            or run["features"] != library["features"] or run["platform"] != TARGET
            or run["target"]["kind"] != ["custom-build"]
            or edge["extern_crate_name"] != run["target"]["name"].replace("-", "_")
            or len(run["dependencies"]) != 1):
        raise ValueError("unreviewed Cargo build script")
    host_edge, = run["dependencies"]
    index = host_edge["index"]
    if type(index) is not int or not 0 <= index < len(units):
        raise ValueError("bad host Cargo unit index")
    host = units[index]
    if (host_edge["extern_crate_name"] != edge["extern_crate_name"]
            or host["mode"] != "build" or host["platform"] is not None
            or host["target"] != run["target"] or host["features"] != run["features"]
            or host["pkg_id"] != run["pkg_id"]):
        raise ValueError("unreviewed host build-script dependency")
    return host


def check_build_script(units, library, edge, run, entry):
    """The ordinary application survey covers empty scripts without host dependencies."""
    host = _script_host(units, library, edge, run)
    if entry.get("build_script") != {"cfgs": [], "env_keys": []}:
        raise ValueError("unreviewed Cargo build script")
    if host["dependencies"]:
        raise ValueError("unreviewed host build-script dependency")


def generated_tree(entry, unit):
    """Reconstruct the hash of a flat OUT_DIR from checked literal includes."""
    files = {}
    for edit in entry.get("transformations") or []:
        if edit.get("kind") != "include!":
            continue
        name = edit["generated"]
        line = edit["line"]
        source = Path(unit["source"])
        lines = source.read_bytes().splitlines()
        if (not re.fullmatch(r"[a-zA-Z0-9_-]+\.rs", name) or name in files
                or edit["file"] != source.name or edit["checked"] != ["library", "test"]
                or type(line) is not int or not 0 < line <= len(lines)
                or lines[line-1] != f'include!(concat!(env!("OUT_DIR"), "/{name}"));'.encode()
                or not re.fullmatch("[0-9a-f]{64}", edit["sha256"])):
            raise ValueError("unreviewed generated Rust input")
        files[name] = bytes.fromhex(edit["sha256"])
    # Same encoding as verified.tree_hash. Extra files or nested directories
    # in the original Cargo build will disagree with this digest.
    digest = sha256()
    for name, data in sorted(files.items()):
        digest.update(name.encode() + bytes((0, 2)) + data)
    return digest.hexdigest()


def _configuration(units, library, edge, run, entry, unit, build):
    """Check host inputs, simple target cfgs and generated Rust files from the locked build."""
    host = _script_host(units, library, edge, run)
    imports = set()
    for dep in host["dependencies"]:
        index = dep["index"]
        if type(index) is not int or not 0 <= index < len(units):
            raise ValueError("bad build dependency index")
        helper = units[index]
        alias = dep["extern_crate_name"]
        if (helper["platform"] is not None or helper["mode"] != "build" or helper["target"]["kind"] != ["lib"]
                or helper["target"]["name"] != alias or alias in imports or helper["dependencies"]
                or not helper["pkg_id"].startswith("registry+https://github.com/rust-lang/crates.io-index#")):
            raise ValueError("unreviewed cfg helper")
        imports.add(alias)
    script, = [item for item in build["scripts"] if item["package_id"] == library["pkg_id"] and item["target"] is True]
    cfgs = script["cfgs"]
    if (entry["build_script"] != {"cfgs": cfgs, "env_keys": []}
            or not all(re.fullmatch(r"[A-Za-z_]\w*", c) for c in cfgs) or len(cfgs) != len(set(cfgs))
            or any(script[k] != [] for k in ("env_keys", "linked_libs", "link_directives", "linked_paths"))
            or not re.fullmatch("[0-9a-f]{64}", script["stdout_sha256"])
            or unit["build_inputs"] != dict(host_macros={}, build_script=dict(
                cfgs=cfgs, out_dir_sha256=generated_tree(entry, unit),
                environment_sha256=sha256(b"{}").hexdigest()))):
        raise ValueError("unreviewed build-script effects")


def survey(run, graph):
    """The returned dictionary covers precisely the given dependencies."""
    return _checked(run, graph, "bald", [])


def check_deps(path, labels):
    """Check the emitted library edge list independently of the Cargo plan."""
    build = (path / "BUILD.bazel").read_text()
    raw, = re.findall(r"^\s*deps = (\[.*\]),$", build, re.M)
    if (len(set(labels)) != len(labels) or sorted(json.loads(raw)) != sorted(["//library/std", *labels])
            or not all(build.count(json.dumps(label)) == 1 for label in labels)):
        raise ValueError(f"changed generated dependencies of {path.name}")


def published_dependencies(entries, graph, helpers):
    labels = {k: v["label"] for k, v in entries.items()}
    tools = {}
    for key, deps in graph.items():
        path = package(labels[key], key.replace("-", "_"))
        needed = [labels[n] for n in deps]
        extra = {p.name.removesuffix("-dependency.json"): p for p in path.glob("*-dependency.json")}
        if sorted(extra) != helpers.get(key, []):
            raise ValueError(f"changed native or dispatch inputs for {key}")
        for name, record in extra.items():
            label = json.loads(record.read_bytes())["library"]
            package(label, "rt_" + name.replace("-", "_"))
            if tools.setdefault(name, label) != label:
                raise ValueError("inconsistent auxiliary libraries")
            needed.append(label)
        check_deps(path, needed)
    return labels, tools


def check_bodies(edit):
    """Require both library and test comparisons from Executable::verify."""
    rows = edit["comparisons"]
    if (len(rows) != 2 or any(type(c["records"]) is not int or c["records"] <= 0
            or not re.fullmatch("[0-9a-f]{64}", c["sha256"]) for c in rows)):
        raise ValueError("incomplete typed MIR comparisons")


def fingerprint(value):
    return isinstance(value, str) and bool(re.fullmatch("[0-9]{1,39}", value)) and int(value) < 1 << 128


def focused(run, graph, application, root):
    """Only a complete successful probe of the requested library closure."""
    require_closure(graph, root)
    return _checked(run, graph, application, [root])


def require_closure(graph, root):
    if root not in graph:
        raise ValueError("missing focused root")
    pending, reachable = [root], set()
    while pending:
        node = pending.pop()
        if node not in graph:
            raise ValueError("missing focused dependency")
        if node not in reachable:
            reachable.add(node)
            pending.extend(graph[node])
    if reachable != set(graph):
        raise ValueError("extra focused dependency")


def _checked(run, graph, application, roots):
    manifest, read = completed(run, ["reach", application, *roots, "--release"])
    entries, selected = validate_units(read, graph, application, roots, manifest["status"])
    return manifest, read, entries, selected


def binding_survey(run, graph, provider):
    """Validate direct callers of one partial C dependency inside a selected application.

    Ordinary library surveys still require a passed library for every edge.
    The provider here has a separate declaration manifest and caller list.
    """
    direct = {key for key, deps in graph.items() if provider in deps}
    if any(set(deps) & direct and key not in direct for key, deps in graph.items()):
        raise ValueError("expected direct binding consumers")
    _, read, entries, selected, data = _bindings(run, graph, provider, direct)
    return read, entries, selected, data


def _bindings(run, graph, provider, direct, root=None):
    roots = []
    if root is not None:
        require_closure(graph, root)
        args = json.loads((run / "invocation.json").read_bytes())["args"]
        if args == ["reach", "bald", root, "--release"]:
            roots = [root]
    manifest, read = completed(run, ["reach", "bald", *roots, "--release"])
    if not direct or provider not in graph or graph[provider]:
        raise ValueError("expected direct binding consumers")
    outcome = read("probes.json").get(provider, {})
    if outcome.get("stage") not in ("partial bindings", "native declarations"):
        raise ValueError("missing declaration provider")
    entries, selected = _validate_units(read, graph, "bald", roots, manifest["status"], provider)
    unit = provider.replace("-", "_")
    entry = entries[provider]
    folder = package(entry["label"], unit)
    data = json.loads((folder / "foreign-bindings.json").read_bytes())
    evidence = [edit["bindings"] for edit in entry["transformations"] if "bindings" in edit]
    if (evidence != [data] or data["target"] != TARGET or data["crate"] != unit
            or any(data[k] != selected[unit][k] for k in ("package_id", "features", "original_sha256"))):
        raise ValueError("wrong C declaration manifest")
    for key in direct:
        proof = data["consumers"].get(key, {})
        checks = proof.get("checks", {})
        hashes = checks.get("mir_sha256")
        binding_usage.partition(proof, data["declarations"])
        if (checks.get("original_sha256") != selected[key.replace("-", "_")]["original_sha256"]
                or not isinstance(hashes, list) or len(hashes) != 2
                or not all(isinstance(h, str) and re.fullmatch("[0-9a-f]{64}", h) for h in hashes)):
            raise ValueError(f"unapproved C binding consumer {key}")
    return manifest, read, entries, selected, data


def replayed_bindings(run, graph, provider, *, root=None):
    """Validate downstream users reached through a checked module re-export."""
    direct = {key for key, deps in graph.items() if provider in deps}
    manifest, read, entries, selected, data = _bindings(run, graph, provider, direct, root)
    paths = _replays(graph, entries, selected, data, provider, direct)
    return manifest, read, entries, selected, data, paths


def _replays(graph, entries, selected, data, provider, direct):
    if set(graph).intersection(data["consumers"]) != direct:
        raise ValueError("unexpected direct binding consumers")
    origins = {n for n in direct if "provider_modules" in data["consumers"][n]}
    paths = origins.copy()
    if not paths or any(data["consumers"][n]["provider_modules"]["application"] != "bald" for n in paths):
        raise ValueError("expected a module re-export in the selected application")
    while True:
        downstream = {k for k, deps in graph.items() if paths.intersection(deps)}
        if downstream <= paths:
            break
        paths.update(downstream)
    forwarded = data.get("forwarded_consumers", {})
    if not set(graph).intersection(forwarded) <= paths - direct:
        raise ValueError("unexpected indirect consumer")
    for name in graph:
        if name not in paths:
            if any(e.get("rule") == "application binding re-export" for e in entries[name]["transformations"] or []):
                raise ValueError(f"unexpected binding replay for {name}")
        elif name in direct:
            checked_reexport(entries, data, name, provider)
        else:
            edit = _replay(entries, name, provider, selected[name.replace("-", "_")]["original_sha256"])
            if name in forwarded:
                _forwarded(forwarded[name], edit, origins.intersection(graph[name]), data["declarations"])
    return sorted(paths)


def _forwarded(proof, edit, parents, declarations):
    """Tie each indirect use to a direct module re-export and both compiler runs."""
    uses = proof.get("uses")
    via = proof.get("via")
    if (not isinstance(uses, list) or not uses or not all(isinstance(n, str) for n in uses)
            or sorted(set(uses)) != uses or not set(uses) <= declarations.keys()
            or not parents or via != sorted(parents)
            or proof.get("original_sha256") != edit["original_sha256"]):
        raise ValueError("unverified indirect binding path or declarations")
    for mode in ("library", "test"):
        if (proof.get(mode) != edit[mode] or type(proof[mode]["renumbered_allocations"]) is not int):
            raise ValueError(f"changed indirect binding {mode} check")


def checked_reexport(entries, data, name, provider):
    """Verify both compiler checks on a binding used through a reexport."""
    approved = data["consumers"][name]["checks"]
    edit = _replay(entries, name, provider, approved["original_sha256"])
    if [edit[mode]["mir_sha256"] for mode in ("library", "test")] != approved["mir_sha256"]:
        raise ValueError(f"different direct consumer MIR for {name}")
    return edit


def _replay(entries, name, provider, original):
    edits = [e for e in entries[name]["transformations"] or [] if e.get("rule") == "application binding re-export"]
    if len(edits) != 1:
        raise ValueError(f"missing or ambiguous binding reexport for {name}")
    edit, = edits
    if (edit["consumer"] != name or edit["consumer_label"] != entries[name]["label"]
            or edit["provider"] != provider or edit["provider_label"] != entries[provider]["label"]
            or edit["classification"] != "foreign" or edit["original_sha256"] != original):
        raise ValueError(f"unverified binding reexport for {name}")
    for mode in ("library", "test"):
        check = edit[mode]
        if (not all(re.fullmatch("[0-9a-f]{64}", check[key]) for key in ("mir_sha256", "resolved_uses_sha256"))
                or type(check["renumbered_allocations"]) is not int or check["renumbered_allocations"] < 0):
            raise ValueError(f"unverified {mode} reexport for {name}")
    return edit


def validate_units(read, graph, application, roots, status):
    """Check the captured Cargo graph and probe results, also for in-process tests."""
    return _validate_units(read, graph, application, roots, status, None)


def checked_aliases(entry, unit, deps):
    """Tie Cargo's local spellings to both compiler configurations."""
    aliases = entry.get("dependency_aliases", {})
    names = {d.replace("-", "_") for d in deps}
    if (not isinstance(aliases, dict) or not aliases.keys() <= names
            or any(not isinstance(a, str) or not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", a)
                   or a in names for a in aliases.values())
            or len(set(aliases.values())) != len(aliases)
            or unit.get("dependency_aliases", {}) != aliases):
        raise ValueError("inconsistent Cargo aliases")
    claims = [item for item in entry.get("transformations") or [] if item.get("rule") == "dependency aliases"]
    if not aliases and not claims:
        return {}
    if not aliases or len(claims) != 1:
        raise ValueError("unexpected alias claim")
    checks, declarations = claims[0]["checked"], claims[0]["declarations"]
    if (not isinstance(declarations, list) or len(declarations) != len(aliases)
            or any(type(d["reexport"]) is not bool for d in declarations)
            or {d["target"]: d["alias"] for d in declarations} != aliases
            or set(checks) != {"library", "test"}
            or any(type(row["input_count"]) is not int or row["input_count"] <= 0
                   or not all(isinstance(row[k], str) and re.fullmatch("[a-f0-9]{64}", row[k])
                              for k in ("mir_sha256", "namespaces_sha256")) for row in checks.values())):
        raise ValueError("incomplete alias evidence")
    return aliases


def _validate_units(read, graph, application, roots, status, provider):
    report, plan = read("report.json"), read("plan.json")
    results = read("probes.json")
    cargo = read("cargo-units.json")
    units = cargo["units"]
    entries = plan["packages"]
    expected = report["expected_units"]
    if roots:
        if (set(entries) != set(graph) or not {k.replace("-", "_") for k in entries} <= set(expected)
                or status != "succeeded"):
            raise ValueError("incomplete focused probe")
    elif len(expected) != len(entries) or {k.replace("-", "_") for k in entries} != set(expected):
        raise ValueError("incomplete application survey")
    if (not graph or report["validated"] is not True or report["application"] != application
            or report["scope"] != "selected application only" or report["target"] != TARGET
            or report["flags"] != ["--release", "--bin", application] or report["flags"] != plan["cargo_flags"]
            or plan["roots"] != (roots or [application]) or plan["action"] != "reach" or plan["target"] != TARGET
            or plan["scope"] != dict(application=application, report="report.json", reusable_libraries=False)
            or report["comparison"]["units"] != len(expected)
            or set(results) != set(report["labels"])
            or plan["eligible_count"] != len(results)
            or {k for k, e in entries.items() if e["eligible"]} != set(results)):
        raise ValueError("incomplete application survey")
    captured = target_units(cargo, expected, application)
    for name, entry in entries.items():
        record = expected[name.replace("-", "_")]
        if (record["features"] != entry["features"] or record["profile"] != entry["cargo_profile"]
                or record["package_id"] != entry["package_id"] or type(entry["eligible"]) is not bool
                or type(entry["external"]) is not bool or entry["label"] != report["labels"].get(name)):
            raise ValueError(f"inconsistent plan for {name}")
    providers = {"native declarations": "native_declarations", "partial bindings": "partial_bindings"}
    for stage, field in providers.items():
        members = {k for k, entry in entries.items() if entry.get("classification") == stage}
        count = plan.get(field, 0)
        if (type(count) is not int or count != len(members)
                or any(not entries[k]["external"] or k not in results for k in members)):
            raise ValueError(f"inconsistent count or origin for {stage}")
    counts = {}
    for name, probe in results.items():
        stage = probe["stage"]
        kind = entries[name].get("classification")
        if stage in providers:
            if (kind != stage or probe.get("mir") is not True
                    or not isinstance(probe.get("label"), str) or probe["label"] != entries[name]["label"]):
                raise ValueError(f"inconsistent binding provider {name}")
        elif stage == "passed MIR" and kind in providers:
            raise ValueError(f"misclassified binding provider {name}")
        elif stage not in {"passed MIR", "mir", "interface", "blocked"}:
            raise ValueError(f"unexpected probe outcome for {name}")
        group = "external" if entries[name]["external"] else "workspace"
        counts.setdefault(group, Counter())[probe["stage"]] += 1
    success = len(results) == len(entries) and all(r["stage"] in ("passed MIR", "native declarations", "partial bindings")
                                                   for r in results.values())
    if counts != read("summary.json") or success != (status == "succeeded"):
        raise ValueError("inconsistent application results")
    selected = {}
    for key, deps in graph.items():
        name = key.replace("-", "_")
        entry, unit = entries[key], expected[name]
        reduction = report["libraries"].get(key, {})
        passed = results.get(key) == {"stage": "passed MIR"}
        if key == provider:
            passed = results[key]["stage"] in providers
        if (not passed or not entry["eligible"] or entry["blockers"]
                or entry["blocked_by"] or not set(deps) <= graph.keys() or len(set(deps)) != len(deps)
                or sorted(deps) != entry["dependencies"] or name in selected
                or unit["kind"] != ["lib"] or unit["profile"]["name"] != "release"
                or (reduction.get("layout") is not None and reduction.get("layout_validated") is not True)
                or report.get("widths", {}).get(key, {"validated": True})["validated"] is not True):
            raise ValueError(f"missing checked application dependency {key}")
        library = captured[name]
        aliases = checked_aliases(entry, unit, deps)
        edge_ids = {}
        script = False
        for edge in library["dependencies"]:
            child = units[edge["index"]]
            if child["platform"] != TARGET:
                if provider is not None:
                    raise ValueError(f"unexpected host edge {key}")
                continue
            if child["target"]["kind"] == ["custom-build"]:
                if script:
                    raise ValueError(f"duplicate build script for {key}")
                if provider is None:
                    check_build_script(units, library, edge, child, entry)
                else:
                    _configuration(units, library, edge, child, entry, unit, read("cargo-build.json"))
                script = True
                continue
            extern = edge["extern_crate_name"]
            target = child["target"]["name"]
            if aliases.get(target, target) != extern or target in edge_ids:
                raise ValueError(f"unreviewed Cargo edge {key}")
            edge_ids[target] = child["pkg_id"]
        if provider is not None and not script and unit.get("build_inputs") not in (None, {"host_macros": {}}):
            raise ValueError(f"unexpected build inputs for {key}")
        if (script != (entry.get("build_script") is not None)
                or edge_ids != {d.replace("-", "_"): entries[d]["package_id"] for d in deps}):
            raise ValueError(f"changed Cargo edges {key}")
        src = Path(unit["source"])
        if src.is_symlink() or src.parent.is_symlink() or src.name != "lib.rs" or tree_hash(src.parent) != unit["original_sha256"]:
            raise ValueError(f"changed original source for {key}")
        package(entry["label"], name)
        selected[name] = unit
    return {k: entries[k] for k in graph}, selected


def capture(run, graph=None):
    """Keep complete successes and checked subsets of a failed survey distinct."""
    if graph is None:
        return checked_report(run, "reach")
    manifest, read, entries, _ = survey(run, graph)
    if manifest["status"] != "failed":
        raise ValueError("expected an incomplete linker translation")
    data = read("report.json")
    data["survey_status"] = manifest["status"]
    data["client_graph"] = graph
    data["labels"] = {k: e["label"] for k, e in entries.items()}
    return data
