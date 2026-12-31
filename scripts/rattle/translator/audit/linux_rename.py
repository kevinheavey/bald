"""Exercise the shared replacement for ordinary std::fs::rename from a release survey or a single probe."""
from hashlib import sha256
import json
from pathlib import Path
import re
import sys
import tempfile

import application
import native_release
import release_client
import rename_calls
from linux_fd import AUTO
from rename_proof import controls
from research import bazel
from verified import ROOT, TARGET, WORKSPACE, package, release_probe, tree_hash

FACADE = b"pub use ::std::fs::rename;\n"
CLIENT = Path(__file__).with_suffix(".rs")
RULE = "ordinary Linux rename"
HELPER = "rt_rename"
LIBRARY = "bald-output-rename"
PROGRAM = "linux_rename"


def support(read, entries, names):
    local = ROOT / "src/rename"
    sources = ("src/lib.rt", "src/nul.rt", "specs/Lib.antt", "proofs/Lib.antt")
    expected = {path: (local / path).read_bytes() for path in sources}
    probe = read("rename-probe.json")
    label = probe["label"]
    helper = package(label, HELPER)
    files = {str(p.relative_to(helper)) for p in helper.rglob("*") if p.is_file()}
    if (probe != {"label": label, "status": {"stage": "passed MIR"}}
            or files != {*sources, "BUILD.bazel"}
            or any((helper / p).read_bytes() != text for p, text in expected.items())
            or "cc_deps" in (helper / "BUILD.bazel").read_text()):
        raise ValueError("wrong Linux rename helper")
    record = dict(library=label, target=TARGET, rust_facade_sha256=sha256(FACADE).hexdigest(),
                  files_sha256={p: sha256(text).hexdigest() for p, text in expected.items()})
    changes = {}
    for name in names:
        unit = entries[name]
        folder = package(unit["label"], name.replace("-", "_"))
        edit, = [e for e in unit["transformations"] if e.get("rule") == RULE]
        if (edit["classification"] != "automatic" or edit["support"] != record
                or json.loads((folder / "rename-dependency.json").read_bytes()) != record
                or (folder / "BUILD.bazel").read_text().count(f'"{label}"') != 1
                or len(edit["rust_mir_sha256"]) != 2 or not edit["sites"]
                or any(not re.fullmatch("[0-9a-f]{64}", h) for h in edit["rust_mir_sha256"])):
            raise ValueError(f"unexpected rename support for {name}")
        changes[name] = edit
    if not changes:
        raise ValueError("no users of the rename helper")
    return label, changes


def apply_rename(text, call, file, types, change):
    prefix = b"std::fs::rename"
    if text.count(call) != 1:
        raise ValueError("ambiguous Linux rename")
    pos = text.index(call)
    expected = dict(file=file, byte=pos, before=prefix.decode(), after="::rt_rename::rename", arguments=types)
    if change["sites"] != [expected] or change["removed_imports"] or not call.startswith(prefix):
        raise ValueError("changed Linux rename")
    return text[:pos] + expected["after"].encode() + text[pos+len(prefix):]


def ordinary_source(entry, unit, edit):
    folder = package(entry["label"], "bald_output_rename")
    text = Path(unit["source"]).read_bytes()
    expected = apply_rename(text, b"std::fs::rename(from, to)\n}", "lib.rs", ["&Path", "&Path"], edit)
    if (entry["transformations"] != [edit] or [f.name for f in (folder / "src").iterdir()] != ["lib.rs"]
            or (folder / "src/lib.rs").read_bytes() != expected):
        raise ValueError("unexpected changes to ordinary renames")


def standalone(run):
    meta, read = release_probe(run, LIBRARY)
    plan, cargo = read("plan.json"), read("cargo-units.json")
    unit, = cargo["units"]
    target = unit["target"]
    crate = LIBRARY.replace("-", "_")
    source = ROOT.parents[2] / "crates" / LIBRARY / "src/lib.rs"
    entry = plan["packages"][LIBRARY]
    if (meta["status"] != "succeeded" or plan["action"] != "probe" or plan["target"] != TARGET
            or plan["cargo_flags"] != ["--release"] or plan["roots"] != [LIBRARY]
            or set(plan["packages"]) != {LIBRARY} or cargo["roots"] != [0] or cargo["version"] != 1
            or read("probes.json") != {LIBRARY: {"stage": "passed MIR"}}
            or unit["platform"] != TARGET or unit["mode"] != "build" or target["name"] != crate
            or target["kind"] != ["lib"] or target["crate_types"] != ["lib"]
            or target["src_path"] != str(source) or target["edition"] != entry["edition"]
            or unit["pkg_id"] != entry["package_id"] or entry["external"]
            or not unit["pkg_id"].startswith("path+" + source.parents[1].as_uri() + "#")
            or unit["profile"]["name"] != "release" or unit["profile"] != entry["cargo_profile"]
            or unit["features"] != [] or entry["features"] != [] or unit["dependencies"] != []
            or entry["dependencies"] != [] or entry["build_script"] is not None):
        raise ValueError("expected one release build of the workspace rename library")
    expected = dict(source=str(source), original_sha256=tree_hash(source.parent), features=[],
                    package_id=unit["pkg_id"], profile=unit["profile"], kind=["lib"])
    return read, plan["packages"], {crate: expected}


def checked(run):
    graph = {LIBRARY: []}
    if json.loads((run / "invocation.json").read_bytes())["args"][0] == "probe":
        read, primary, units = standalone(run)
    else:
        _, read, primary, units = application.survey(run, graph)
    labels, helpers = application.published_dependencies(primary, graph, {LIBRARY: ["rename"]})
    entries = read("plan.json")["packages"]
    results = read("probes.json")
    users = [k for k, e in entries.items() if e.get("label")
             and any(change.get("rule") == RULE for change in e["transformations"])]
    if any(results[k] != {"stage": "passed MIR"} for k in users):
        raise ValueError("a consumer of the Linux rename helper failed MIR")
    label, edits = support(read, entries, users)
    if helpers["rename"] != label:
        raise ValueError("wrong Linux rename helper dependency")
    ordinary_source(entries[LIBRARY], units["bald_output_rename"], edits[LIBRARY])
    return read, (label, labels[LIBRARY], edits, units, CLIENT.read_bytes())


def exercise(binary, rattle):
    return dict(helper=rename_calls.exercise(binary, rattle),
                package=rename_calls.exercise(binary, rattle, package=True))


def proved(label, caller, source):
    with tempfile.TemporaryDirectory(prefix="path_verdict_", dir=WORKSPACE) as name:
        folder = Path(name)
        (folder / "src").mkdir()
        (folder / "src/main.rs").write_bytes(source)
        (folder / "proofs").mkdir()
        (folder / "proofs/Lib.antt").write_text(AUTO)
        deps = ["//library/std", label, caller]
        (folder / "BUILD.bazel").write_text(
            'load("//bazel:rules.bzl", "rattle_binary")\n'
            f'rattle_binary(name="{PROGRAM}", crate_edition="2024", const_eval=True,\n'
            '    debug_assertions=False, proved=True, fallback=False, o3=True,\n'
            f'    deps={json.dumps(deps)})\n')
        stamp = tree_hash(folder)
        target = f"//{folder.name}:{PROGRAM}"
        build = bazel(target, check=False)
        if build.returncode:
            raise RuntimeError(build.stderr[-3200:])
        output = WORKSPACE / "bazel-bin"
        binary = output / folder.name / PROGRAM
        programs = [binary, *(output / key[2:] / key.rsplit("/", 1)[-1] for key in (label, caller))]
        for path in programs:
            if (not path.with_suffix(".theorem").stat().st_size or path.with_suffix(".unproved").exists()
                    or path.with_suffix(".verdict.axioms").exists() or path.with_suffix(".axioms").exists()):
                raise ValueError(f"expected a checked theorem for {path.name}")
        verdict = binary.with_suffix(".verdict")
        digest = sha256(verdict.read_bytes()).hexdigest()
        if not verdict.stat().st_size or verdict.read_bytes() != binary.read_bytes() or tree_hash(folder) != stamp:
            raise ValueError("missing verdict, wrong executable or changed client")
        result = exercise(verdict, True)
        if sha256(verdict.read_bytes()).hexdigest() != digest or tree_hash(folder) != stamp:
            raise ValueError("changed verdict or client during execution")
        return result, digest


def paired(read, label, caller, edits, units, source):
    with tempfile.TemporaryDirectory() as work:
        facade = b"mod rt_rename {\n" + FACADE + b"}\n"
        rust, outputs = native_release.exact_reference(Path(work), PROGRAM, facade + source, units)
        release_client.cargo_configuration(read, units, rust.parent, outputs)
        reference = exercise(rust, False)
    observed, digest = proved(label, caller, source)
    if observed != reference:
        raise ValueError("rename outcomes changed")
    counts = {k: len(e["sites"]) for k, e in edits.items()}
    return dict(verdict_sha256=digest, rejected=controls(label), users=counts, **observed)


def compare(run):
    read, inputs = checked(run)
    results = paired(read, *inputs)
    if checked(run)[1] != inputs:
        raise ValueError("rename inputs changed")
    print(json.dumps(dict(capture=run.name, label=inputs[0], **results), sort_keys=True))


if __name__ == "__main__":
    compare(Path(sys.argv[1]).resolve(strict=True))
