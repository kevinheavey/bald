"""Compare actual byte clients with Rust. Keep strict and runtime-only builds separate."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import tempfile

import byte_mir
import cpu
import memchr_release
import research
from verified import ROOT, TARGET, WORKSPACE, completed, package, tree_hash

REQUEST = "bstr@1.13.1"
DIRECT = ("byte_strings", "byte_owners", "byte_transfers", "byte_comparisons", "byte_assertions", "byte_ranges",
          "byte_records", "byte_inputs", "byte_arguments", "byte_index_calls", "byte_references", "byte_cow",
          "byte_roundtrips", "byte_queries", "byte_traits", "byte_forwarding", "byte_copies", "byte_identity",
          "byte_formatting", "byte_unicode", "byte_result_text", "byte_ascii", "byte_word_search", "byte_text_cast",
          "byte_insertions")
RUST_TEST = "slice_owner::exported::tests::differential::byte_overlay_vs_original_rust"
DIRECT_TEST = "slice_owner::exported::tests::differential::selected_byte_drivers"
CLIENT_TEST = "slice_owner::exported::tests::differential::requested_byte_clients"


def checked_reference(folder, *, direct=False, clients=()):
    """Build the original graph and let the real translator project the clients."""
    test, key = (DIRECT_TEST, "BALD_BYTE_DIRECT") if direct else (RUST_TEST, "BALD_BYTE_DRIVERS")
    env = dict(os.environ)
    if clients:
        if direct or len(set(clients)) != len(clients) or set(clients).intersection(DIRECT):
            raise ValueError("expected distinct application byte drivers")
        test, key = CLIENT_TEST, "BALD_BYTE_CLIENTS"
        env["BALD_BYTE_CASES"] = json.dumps(clients)
    subprocess.run(
        ["cargo", "test", "--locked", test, "--", "--exact", "--ignored", "--nocapture"],
        cwd=ROOT, env={**env, key: str(folder)}, check=True,
    )
    data = json.loads((folder / "reference.json").read_bytes())
    if data["target"] != TARGET or not data["cases"]:
        raise ValueError("unexpected byte reference")
    if direct and (set(data["cases"]) != set(DIRECT) or set(data["units"]) != {"bstr", "memchr"}
                   or any(e["libraries"] != ["bstr"] for e in data["cases"].values())):
        raise ValueError("expected all direct drivers and the selected byte dependency")
    if clients and (set(data["cases"]) != set(clients) or not {"bstr", "memchr"} <= data["units"].keys()
                    or any(not set(e["libraries"]) - {"bstr"} or set(e["libraries"]) - data["units"].keys()
                           for e in data["cases"].values())):
        raise ValueError("expected requested application drivers and all their imports")
    return data


def client(folder, name, entry):
    files = [(ROOT / "fixtures" / (name + ".rs"), "source"), (folder / (name + ".rs"), "client"),
             (folder / (name + ".out"), "stdout"), (folder / (name + ".err"), "stderr")]
    checked = {}
    for path, field in files:
        contents = path.read_bytes()
        if path.is_symlink() or sha256(contents).hexdigest() != entry[field]:
            raise ValueError(f"changed {name} {field}")
        checked[field] = contents
    if (checked["stdout"].count(b"\n") != entry["rows"] or not entry["rows"]
            or checked["stderr"].count(b"\n") != entry["warnings"]):
        raise ValueError(f"incorrect byte coverage for {name}")
    return checked


def check_slice_copies(owner):
    # Keep the pre-fix runs replayable as negative controls. Require
    # both post-edit observations when the exact copy rule was used.
    rows = [owner["details"], *owner["checks"]]
    if len(rows) != 3 or [c.get("exact_slice_copies", 0) for c in rows] not in ([0] * 3, [3] * 3):
        raise ValueError("incomplete exact slice copy evidence")


def validate_provider(entry):
    folder = package(entry["label"], "bstr")
    edits = {edit.get("rule"): edit for edit in entry["transformations"]}
    owner = edits["public byte slice carriers"]
    details = owner["details"]
    marker = json.loads((folder / "byte_strings.json").read_bytes())
    check_slice_copies(owner)
    comparisons = [f"bstr::bstring::BString|core::cmp::{tr}|{target}" for tr in ("PartialEq", "PartialOrd")
                   for target in ("[u8]", "str")]
    if (entry["features"] != ["alloc", "std"] or not entry["package_id"].endswith("#" + REQUEST)
            or entry["dependencies"] != ["memchr"]
            or details["family"] != "bstr::bstr::BStr" or not marker["local"]
            or details["family"] != marker["family"] or marker["query_key"] != details["query_key"]
            or details["query_key"] != "bstr::bstring::BString" or not details["cow"]
            or details["ordered_key"] != marker["ordered_key"] or marker["ordered_key"] != marker["query_key"]
            or not marker["boxed_bytes"] or not details["boxed_bytes"]
            or details["owner_comparisons"] != comparisons or marker["owner_comparisons"] != comparisons
            or details["owner_traits"] != ["core::default::Default", "core::fmt::Debug", "core::fmt::Display"]
            or details["comparisons"] != 43 or details["direct_traits"] != 59
            or sorted(s for s in details["support"] if s.startswith(("core::convert::AsRef::", "core::convert::AsMut::")))
            != ["core::convert::AsMut::[u8]", "core::convert::AsRef::[u8]", "core::convert::AsRef::str"]
            or details["layouts"] != {k: [16, 8] for k in ["Shared", "Unique", "Owned"]}
            or edits["borrowed byte inputs"]["parameters"] != 13
            or len(marker["shared_inputs"]) != 12
            or marker["shared_inputs"] != edits["borrowed byte inputs"]["shared_inputs"]
            or edits["borrowed byte inputs"]["shared_carrier"] != "crate::__BaldSharedBStr"):
        raise ValueError("review changed release byte projections")
    return details


def checked_subset(name, entry, original, app):
    """Check the application reduction independently from its layout projection.

    Replay the three blanked formatting derives for the two byte libraries.
    Other dependencies can have checked layouts even if the unused-item
    reduction was rejected. Never count those rejected cuts as applied.
    """
    edits = [e for e in entry["transformations"] if e.get("rule") == "closed application"]
    record = app["libraries"].get(name) if app else None
    layout = record.get("layout") if record else None
    subset = record and record["decision"] == "application subset"
    if record and (layout is not None or record.get("layout_validated") is not None):
        if (record.get("layout_validated") is not True or not isinstance(layout, dict)
                or not isinstance(layout.get("rule"), str) or not layout["rule"] or app.get("validated") is not True
                or layout.get("scope", "selected application only") != "selected application only"
                or name in {"bstr", "memchr"}):
            raise ValueError(f"unvalidated layout for {name}")
    if not edits:
        if subset or layout is not None:
            raise ValueError(f"missing reduction for {name}")
        return []
    edit, = edits
    if (not record or edit["application"] != "bald"
            or record["package_id"] != entry["package_id"] or record["features"] != entry["features"]
            or record["original_sha256"] != edit["source_sha256"]
            or (subset and not record["candidates"])
            or (not subset and (layout is None or record["decision"] not in {"unchanged", "rejected"}))
            or tree_hash(original) != edit["source_sha256"]):
        raise ValueError(f"unvalidated reduction of {name}")
    ranges = []
    if name not in {"bstr", "memchr"}:
        reasons = {cut["reason"] for cut in record["candidates"]} if subset else set()
        if layout is not None:
            reasons.add(f"layout ({layout['rule']})")
        return sorted(reasons)
    with tempfile.TemporaryDirectory() as tmp:
        root = shutil.copytree(original, Path(tmp) / "src", symlinks=True)
        for cut in record["candidates"]:
            rel = Path(cut["source"])
            start, end = cut["start"], cut["end"]
            if (rel.is_absolute() or ".." in rel.parts or cut["reason"] != "standalone Debug derive"
                    or not cut["owners"] or not all(owner.endswith("as core::fmt::Debug>::fmt")
                                                    for owner in cut["owners"])):
                raise ValueError(f"unexpected {name} projection")
            file = root / rel
            source = file.read_bytes()
            if not (0 <= start < end <= len(source)) or source[start:end] != b"#[derive(Debug)]":
                raise ValueError(f"unverified {name} derive")
            file.write_bytes(source[:start] + b" " * (end - start) + source[end:])
            ranges.append([cut["source"], start, end])
        if len(ranges) != 3 or tree_hash(root) != edit["reduced_sha256"]:
            raise ValueError(f"changed {name} reduction")
    return ranges


def closure(entries, roots):
    pending = list(roots)
    seen = set()
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        pending += [dep.replace("-", "_") for dep in entries[name]["dependencies"]]
    return sorted(seen)


def checked_mir(entry, name, stage, unit, native):
    folder = package(entry["label"], name)
    kind = entry["classification"]
    if kind not in ("native declarations", "partial bindings"):
        if stage != {"stage": "passed MIR"}:
            raise ValueError(f"no MIR for {name}")
        return
    # Only the generated bindings reached MIR in this case. Do not count
    # this as a translation of the whole foreign library (notably libc).
    manifest = json.loads((folder / "foreign-bindings.json").read_bytes())
    edit, = (t for t in entry["transformations"] if "bindings" in t)
    if (stage != dict(stage=kind, mir=True, label=entry["label"]) or edit["bindings"] != manifest
            or manifest["original_sha256"] != unit["original_sha256"] or not manifest["declarations"]
            or manifest["package_id"] != entry["package_id"] or manifest["target"] != TARGET
            or manifest["features"] != unit["features"] or manifest["crate"] != name):
        raise ValueError(f"unvalidated foreign projection for {name}")
    native.setdefault("bindings", {})[name] = dict(kind=kind, declarations=len(manifest["declarations"]))


def inputs(path, reference, cases):
    """Select only complete release closures. A failed sibling is never a MIR pass."""
    args = json.loads((path / "invocation.json").read_bytes())["args"]
    if not (args == ["probe", REQUEST, "--release"] or
            args[:2] == ["reach", "bald"] and args[-1] == "--release"
            and all(not arg.startswith("-") for arg in args[2:-1])):
        raise ValueError("expected a release bstr probe or a release Bald application capture")
    manifest, read = completed(path, args)
    plan = read("plan.json")
    probes = read("probes.json")
    if plan["target"] != TARGET or plan["action"] != args[0]:
        raise ValueError("different probe or platform")
    entries = {name.replace("-", "_"): entry for name, entry in plan["packages"].items()}
    if len(entries) != len(plan["packages"]):
        raise ValueError("ambiguous library names")
    units = read("cargo-units.json")["units"]
    app = None
    if args[0] == "reach":
        app = read("report.json")
        if (not app["validated"] or app["application"] != "bald" or app["target"] != TARGET
                or app["scope"] != "selected application only"
                or app["flags"] != ["--release", "--bin", "bald"] or plan["cargo_flags"] != app["flags"]
                or plan["scope"] != dict(application="bald", report="report.json", reusable_libraries=False)
                or set(app["labels"]) != set(probes) or app["comparison"]["units"] != len(app["expected_units"])):
            raise ValueError("unvalidated application capture")
        if any(case in DIRECT for case in cases):
            raise ValueError("use the complete release probe for bstr clients")
    elif (manifest["status"] != "succeeded" or set(entries) != {"bstr", "memchr"} or len(units) != 2
          or set(probes) != set(entries) or plan["roots"] != ["bstr"] or plan["cargo_flags"] != ["--release"]
          or any(case not in DIRECT for case in cases)):
        raise ValueError("expected complete bstr release closure")
    roots = {lib for case in cases for lib in reference["cases"][case]["libraries"]}
    labels = {}
    native = {}
    reductions = {}
    clients = {}
    for name in closure(entries, roots):
        entry = entries[name]
        key, = [k for k in plan["packages"] if k.replace("-", "_") == name]
        if not entry["eligible"] or entry["cargo_profile"]["name"] != "release":
            raise ValueError(f"no generated release library for {name}")
        unit, = [u for u in units if u["pkg_id"] == entry["package_id"] and u["platform"] == TARGET
                 and u["target"]["name"] == name and u["mode"] == "build"]
        source = Path(unit["target"]["src_path"]).parent
        expected = dict(package_id=entry["package_id"], features=entry["features"],
                        original_sha256=tree_hash(source), profile="release")
        edges = sorted(units[d["index"]]["target"]["name"] for d in unit["dependencies"]
                       if units[d["index"]]["platform"] == TARGET and units[d["index"]]["target"]["kind"] == ["lib"])
        if (unit["features"] != entry["features"] or unit["profile"] != entry["cargo_profile"]
                or sorted(k.replace("-", "_") for k in entry["dependencies"]) != edges
                or reference["units"][name] != expected):
            raise ValueError(f"reference graph differs for {name}")
        if app and (app["labels"][key] != entry["label"]
                    or app["expected_units"][name]["original_sha256"] != expected["original_sha256"]):
            raise ValueError(f"changed application source for {name}")
        labels[name] = entry["label"]
        checked_mir(entry, name, probes[key], expected, native)
        if changes := checked_subset(key, entry, source, app):
            reductions[name] = changes
        if name != "bstr" and "bstr" in closure(entries, [name]):
            folder = package(entry["label"], name)
            marker = json.loads((folder / "byte_strings.json").read_bytes())
            helpers = marker.get("test_helpers", {})
            changes = [e["details"] for e in entry["transformations"] if e.get("rule") == "borrowed byte string consumers"]
            if (marker["local"] or marker["family"] != "bstr::bstr::BStr"
                    or marker["query_key"] != "bstr::bstring::BString"
                    or marker["ordered_key"] != marker["query_key"] or not marker["boxed_bytes"]
                    or any(not m["files"] or m["original"] == m["after"] for m in helpers.values())
                    or changes != ([marker] if marker["files"] or helpers else [])):
                raise ValueError(f"inconsistent byte client metadata for {name}")
            clients[name] = dict(files=len(marker["files"]), projected_test_dependencies=sorted(helpers),
                                 missing_tests=marker["missing_test_dependencies"])
        if name == "memchr":
            _, _, feature = cpu.checked_unit(manifest, read, entry, unit)
            native["memchr"] = memchr_release.check_edits(entry, read, feature)
        for edit in entry["transformations"]:
            if edit.get("classification") == "foreign":
                native.setdefault("foreign", []).append([name, edit["rule"]])
    if "bstr" not in labels or "memchr" not in native:
        raise ValueError("not a byte-string comparison")
    details = validate_provider(entries["bstr"])
    return dict(labels=labels, native=native, comparisons=details["comparisons"], command=args,
                exact_slice_copies=details.get("exact_slice_copies", 0),
                clients=clients, reductions=reductions)


def strict_library(folder, label, name, role):
    stamp = tree_hash(folder)
    strict = research.bazel(label, check=False)
    if tree_hash(folder) != stamp:
        raise RuntimeError(f"{name} changed during theorem checks")
    # A name resolution, MIR or infrastructure failure does not establish
    # a proof failure. Report each failing theorem action by its own label.
    actions = research.failures(strict.stderr) if strict.returncode else {}
    for line in strict.stderr.splitlines():
        if line.startswith(("ERROR:", "found ", "error:")):
            print(line)
    print(json.dumps(dict(case=name, role=role, strict_library=label, input=stamp,
                          strict_build=not strict.returncode, diagnostics=actions,
                          executable_verdict_attempted=False)), flush=True)


def driver_library(folder, name, source, deps):
    crate = folder / name
    (crate / "src").mkdir(parents=True)
    (crate / "src/lib.rs").write_bytes(source)
    libraries = json.dumps(["//library/std", *deps])
    (crate / "BUILD.bazel").write_text(
        'load("//bazel:rules.bzl", "rattle_library")\n'
        f'rattle_library(name="{name}", crate_edition="2024", const_eval=True, '
        f'debug_assertions=False, deps={libraries})\n')
    return crate


def checked_client(folder, name, source, deps):
    # The release graph imports a native CPU detector. A strict executable
    # would require foreign axioms. Ask for the library theorems with no
    # such assumptions, then use a distinct runtime target.
    crate = driver_library(folder, name, source, deps)
    strict_library(folder, f"//{folder.name}/{name}", name, "driver")
    return hosted_image(folder, crate, source, deps)


def hosted_image(folder, crate, source, deps):
    # Even a successful library build cannot vouch for this hosted
    # executable. Build it in a separate package with the exact same source.
    out = cpu.translated(folder, deps[0], source, False, dependencies=deps[1:])
    binary = out / "queries"
    if ((folder / "src/main.rs").read_bytes() != source or (crate / "src/lib.rs").read_bytes() != source
            or binary.with_suffix(".verdict").exists()
            or binary.read_bytes() != binary.with_suffix(".unproved").read_bytes()):
        raise RuntimeError("unverified byte client or runtime marker")
    return binary


def panic_payload(result, expected):
    text = result.stderr
    if text.startswith(b"panicked at "):
        _, separator, payload = text.partition(b":\n")
        if not separator:
            return False
    elif text.startswith(b"panicked: "):
        payload = text.removeprefix(b"panicked: ")
    else:
        return False
    return (result.returncode in (-signal.SIGILL, -signal.SIGABRT)
            and not result.stdout and payload == expected)


def execute(path, expected, case, assertions=()):
    for _ in range(2):
        with tempfile.TemporaryDirectory() as work:
            result = subprocess.run([path], cwd=work, capture_output=True, timeout=180, check=True)
            if list(Path(work).iterdir()):
                raise ValueError(f"unexpected output files from {case}")
        for stream in ("stdout", "stderr"):
            actual = getattr(result, stream)
            want = expected[stream]
            if actual != want:
                offset = next((i for i, (a, b) in enumerate(zip(actual, want)) if a != b), min(len(actual), len(want)))
                raise ValueError(f"{case} {stream} differs at byte {offset} ({len(actual)} vs {len(want)})")
    if len(assertions) != {"byte_assertions": 8, "byte_insertions": 4}.get(case, 0):
        raise ValueError(f"incorrect assertion coverage for {case}")
    if case == "byte_assertions":
        for index in range(8, 11):
            with tempfile.TemporaryDirectory() as work:
                r = subprocess.run([path, str(index)], cwd=work, capture_output=True, timeout=30)
                if r.returncode or r.stdout or r.stderr or list(Path(work).iterdir()):
                    raise ValueError(f"unexpected debug assertion {index}: {r}")
    if case == "byte_index_calls" or assertions:
        # The Rust control compares complete unwind messages. Rattle
        # reports the kind of failed bounds check without Rust's indices.
        # Its assertion text has to agree byte for byte with Rust.
        failures = [text.encode() for text in assertions] if assertions else [
            b"index out of bounds\n" if i in (0, 1, 8, 9) else b"range out of bounds, or not on a char boundary\n"
            for i in range(10)]
        for index, payload in enumerate(failures):
            previous = None
            for _ in range(2):
                with tempfile.TemporaryDirectory() as work:
                    r = subprocess.run([path, str(index)], cwd=work, capture_output=True, timeout=30)
                    if (not panic_payload(r, payload) or list(Path(work).iterdir())
                            or (previous is not None and previous != (r.returncode, r.stderr))):
                        raise ValueError(f"review {case} panic {index}: {r.returncode} {r.stderr!r}")
                    previous = r.returncode, r.stderr
        print(json.dumps(dict(case=case, expected_aborts=len(failures), repetitions=2)), flush=True)


def comparison(path, folder, reference, name, attempted, *, mir_only=False, interpret=None):
    # A failed sibling shouldn't hide an accepted dependency closure.
    selected = inputs(path, reference, [name])
    print(json.dumps(dict(case=name, mir=selected, rust_repetitions=2)), flush=True)
    entry = reference["cases"][name]
    source = client(folder, name, entry)
    libraries = [selected["labels"][dep] for dep in entry["libraries"]]
    if mir_only or interpret is not None:
        with tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="byte_audit_") as build:
            crate = driver_library(Path(build), name, source["client"], libraries)
            execution = None if interpret is None else (source, interpret)
            result = byte_mir.check(crate, path, selected, execution=execution)
            if (client(folder, name, entry) != source or inputs(path, reference, [name]) != selected
                    or (crate / "src/lib.rs").read_bytes() != source["client"]):
                raise ValueError("byte driver inputs changed")
            print(json.dumps(dict(case=name, driver=result, **entry)), flush=True)
        return
    # Ask about the actual provider and selected consumer before compiling
    # a driver. Otherwise a client syntax error can obscure both results.
    for dep in ["bstr", *entry["libraries"]]:
        label = selected["labels"][dep]
        if label not in attempted and (dep == "bstr" or dep in selected["clients"]):
            strict_library(package(label, dep), label, dep, "provider" if dep == "bstr" else "consumer")
            attempted.add(label)
    with tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="byte_audit_") as build:
        binary = checked_client(Path(build), name, source["client"], libraries)
        compare_image(Path(build), binary, path, folder, reference, name, selected, source)


def compare_image(build, binary, path, folder, reference, name, selected, source):
    entry = reference["cases"][name]
    stamp = tree_hash(build)
    executable = sha256(binary.read_bytes()).hexdigest()
    execute(binary, source, name, entry["assertions"])
    if (tree_hash(build) != stamp or sha256(binary.read_bytes()).hexdigest() != executable
            or client(folder, name, entry) != source or inputs(path, reference, [name]) != selected):
        raise ValueError("byte comparison inputs changed")
    print(json.dumps(dict(case=name, verdict=False, unproved=True, repetitions=2,
                          linkage="mixed graph with native Rust CPU detector", executable=executable,
                          build=stamp, **entry)), flush=True)


def compare(path, requested, *, keep_going=False, mir_only=False, interpret=None):
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp) / "clients"
        cases = requested or DIRECT
        direct = all(name in DIRECT for name in cases)
        reference = checked_reference(folder, direct=direct, clients=() if direct else cases)
        if any(name not in reference["cases"] for name in cases):
            raise ValueError("unknown byte fixture")
        attempted = set()
        failed = []
        for name in cases:
            try:
                comparison(path, folder, reference, name, attempted, mir_only=mir_only, interpret=interpret)
            except (ValueError, RuntimeError, OSError, subprocess.SubprocessError) as error:
                if not keep_going:
                    raise
                print(json.dumps(dict(case=name, comparison_error=str(error))), flush=True)
                failed.append(name)
        if failed:
            raise RuntimeError(f"failed byte comparisons: {', '.join(failed)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--keep-going", action="store_true",
                        help="run independent cases after an error and still exit nonzero")
    stages = parser.add_mutually_exclusive_group()
    stages.add_argument("--mir-only", action="store_true",
                        help="check each driver interface and its full MIR closure without proof or execution")
    stages.add_argument("--interpret", metavar="SEED", type=int,
                        help="compare unproved MIR main with Rust using this seed, without any native calls")
    parser.add_argument("run", type=Path)
    parser.add_argument("cases", nargs="*")
    options = parser.parse_args()
    if options.interpret is not None and not 0 <= options.interpret < 2 ** 64:
        parser.error("SEED must fit in a u64")
    compare(options.run.resolve(strict=True), options.cases, keep_going=options.keep_going, mir_only=options.mir_only,
            interpret=options.interpret)
