"""Exercise the translated parallel iterator graph, including client-only widths.

The ordinary comparison must still decline execution at the volatile
dependency. Validate that boundary before running the separate native audit.
"""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import application
from iterators import CLIENT, EXPECTED
from native_release import compiler
import research
from verified import ROOT, TARGET, WORKSPACE, completed, package, tree_hash
import volatile_pool as pool

GRAPH = {**pool.GRAPH, "either": [], "rayon": ["either", "rayon_core"], "bald-par": ["rayon"]}
PARAM = "rayon::slice::windows::ArrayWindows@2"
SOURCE = "slice/windows.rs"
WIDTHS = [1, 2, 8]


def digest(data):
    return sha256(data).hexdigest()


def compare(reach, client=CLIENT):
    result = subprocess.run([ROOT / "run", "compare", reach, client], cwd=ROOT, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, flush=True)
    if (result.returncode == 0 or
            "native input for crossbeam_deque requires an explicit ABI and contract review" not in result.stdout):
        raise RuntimeError("expected the explicit volatile input review")
    path, = re.findall(r"^Reports: (.+)$", result.stdout, re.M)
    return Path(path)


def witness(width, edit, before, after):
    marker = "__Width" + digest(PARAM.encode())[:10]
    empty = (f"\nstruct {marker}<const N:usize>;\n"
             f"trait {marker}Bound {{ const VALUE:usize; }}\n").encode()
    extra = b"".join(
        f"impl {marker}Bound for {marker}<{n}> {{ const VALUE:usize = {n} - 1; }}\n".encode()
        for n in WIDTHS)
    if (not before.endswith(empty) or after != before + extra
            or width["rule"] != "checked const predecessor" or width["marker"] != marker
            or width["parameter"] != PARAM or width["source"] != SOURCE
            or width["output_sha256"] != digest(before) or width["validated"] is not True
            or width["checked"] != ["library", "test"] or width["selected_widths"] != []
            or width["additional_test_widths"] != [] or len(width["bounds"]) != 2
            or width["tracked_references"] != 69
            or edit != dict(source=SOURCE, parameter=PARAM, used=WIDTHS, added=WIDTHS,
                            before=digest(before), after=digest(after))):
        raise ValueError("unaccounted width or changed iterator operation")


def inventory(path):
    return {str(p.relative_to(path)): p.read_bytes() for p in path.rglob("*") if p.is_file()}


def check_packages(width, edits, original, variants):
    changed = {name for name in original if original[name] != variants[name]}
    if changed != {"rayon", "bald-par"} or set(original) != set(variants) or set(edits) != {"rayon"}:
        raise ValueError("unexpected client closure")
    for name in changed:
        ident = name.replace("-", "_")
        before = inventory(package(original[name], ident))
        after = inventory(package(variants[name], ident))
        if name == "bald-par":
            source = before["BUILD.bazel"]
            old, new = [f'"{labels["rayon"]}"'.encode() for labels in (original, variants)]
            if source.count(old) != 1:
                raise ValueError("missing iterator dependency")
            before["BUILD.bazel"] = source.replace(old, new)
        else:
            for prefix in ("src/", "rust-reference/src/"):
                field = prefix + SOURCE
                witness(width, edits[name], before.pop(field), after.pop(field))
        if before != after:
            raise ValueError(f"unaccounted changes to {name}")


def rules(entry, original):
    changes = entry["transformations"]
    for rule in ["forwarded tuple equality", "implied associated lifetime",
                 "private iterator predicate", "mutable slice forwarding", "generic owned collection"]:
        change, = [c for c in changes if c["rule"] == rule]
        if len(change["sites"]) != 1:
            raise ValueError(f"review new {rule} sites")
    methods, = [c for c in changes if c["rule"] == "standard collection extension"]
    ops = [s["operation"] for s in methods["sites"]]
    kinds = ["boxed", "os_cow", "os_ref", "os_string", "set"]
    if (sorted(ops) != sorted(kinds * 2)
            or len(methods["expanded_blocks"]) != 5 or len(methods["rust_mir_sha256"]) != 2
            or methods["tracked_references"] != 69):
        raise ValueError("unreviewed collection adaptations")
    text = (original / "src/lib.rs").read_bytes()
    body = b"".join((ROOT / "src/bulk" / (k + ".rs.in")).read_bytes() for k in ["base", *kinds])
    if methods["helper_sha256"] != digest(body) or text.count(b"\nmod __rt_bulk {\n" + body + b"}\n") != 1:
        raise ValueError("collection helper mismatch")


def inputs(reach, run):
    focused = json.loads((reach / "invocation.json").read_bytes())["args"] == [
        "reach", "bald-wasm", "bald-par", "--release"]
    if focused:
        app, read, entries, expected = application.focused(reach, GRAPH, "bald-wasm", "bald-par")
    else:
        app, read, entries, expected = application.survey(reach, GRAPH)
    status, queue, _, helper, archive, _ = pool.check_inputs(app, read, entries, expected)
    original = {name: entry["label"] for name, entry in entries.items()}
    if (app["status"] != status or not queue.items() <= original.items()
            or {k: e["features"] for k, e in entries.items()} !=
            {**pool.FEATURES, "rayon": [], "either": [], "bald-par": []}):
        raise ValueError("changed application graph")
    rules(entries["rayon"], package(original["rayon"], "rayon"))
    width = read("report.json")["widths"]["rayon"]
    manifest, checked = completed(run, ["compare", str(reach), str(CLIENT)])
    report = checked("comparison.json")
    src = CLIENT.read_bytes()
    if focused:
        if "application_subset" in report:
            raise ValueError("unexpected subset in successful focused comparison")
    else:
        selection = report["application_subset"]
        if (selection["application_status"] != "failed" or status != "failed"
                or selection["packages"] != sorted(GRAPH) or selection["scope"] != "client only"
                or selection["roots"] != ["bald-par", "rayon"] or selection["driver_sha256"] != digest(src)):
            raise ValueError("unexpected application subset")
    evidence = report["client_widths"]
    labels = evidence["labels"]
    if (manifest["status"] != "failed" or report["matched"] is not False or report["commands"]
            or report["blocked"] != dict(unit=pool.QUEUE, reason="native input requires an explicit ABI and contract review")
            or report["application_capture"] != str(reach)
            or any(record["driver_sha256"] != digest(src) for record in [report, evidence])
            or evidence["scope"] != "client only" or evidence["captured_labels"] != original
            or report["target"] != TARGET or report["profile"]["name"] != "release"
            or set(report["units"]) != set(expected)
            or checked("probes.json") != {k: {"stage": "passed MIR"} for k in GRAPH}
            or checked("volatile-probe.json") != read("volatile-probe.json")):
        raise ValueError("unexpected comparison result")
    for name, label in labels.items():
        ident = name.replace("-", "_")
        unit, source = report["units"][ident], expected[ident]
        if (unit["label"] != label or unit["staged_sha256"] != tree_hash(package(label, ident) / "src")
                or any(unit[k] != source[k] for k in ("original_sha256", "features", "package_id"))):
            raise ValueError(f"changed client inputs for {name}")
    check_packages(width, evidence["providers"], original, labels)
    return status, labels, expected, helper, archive, src


def exercise(exe):
    child = subprocess.run([exe], stdin=subprocess.DEVNULL, capture_output=True, timeout=90)
    if child.returncode or child.stderr or child.stdout != EXPECTED:
        raise RuntimeError(f"iterator workload failed {child!r}")


def exercise_comparison(reach, run):
    snapshot = inputs(reach, run)
    status, labels, expected, helper, archive, src = snapshot
    with (tempfile.TemporaryDirectory() as tmp,
          tempfile.TemporaryDirectory(prefix="parallel_", dir=WORKSPACE) as folder):
        reference = Path(tmp) / "original"
        flags = compiler(["bald-par"], ["bald_par", "rayon", "rayon_core"], expected=expected)
        subprocess.run([*flags, "-", "-o", reference], input=src, check=True)
        result = research.bazel(helper, check=False)
        if not result.returncode:
            raise RuntimeError("review successful helper proof before testing clients")
        pool.check_proof(helper, result.stderr)
        deps = [labels[name] for name in ("bald-par", "rayon", "rayon_core")]
        path = research.trial(Path(folder), "iterators", src, deps, result.stderr,
                              tree_hash(package(helper, "rt_volatile")), checked=helper, foreign=True)
        pool.check_linked(path.read_bytes(), *(subprocess.check_output(["objdump", flag, path], text=True)
                                               for flag in ["-h", "-t"]))
        for _ in range(2):
            exercise(reference)
            exercise(path)
    if inputs(reach, run) != snapshot:
        raise RuntimeError("iterator graph changed during comparison")
    print(json.dumps(dict(capture=reach.name, comparison=run.name, capture_status=status,
                          application=json.loads((reach / "report.json").read_bytes())["application"],
                          client_widths=WIDTHS, workers=[1, 2, 4], elements=65536, repetitions=2,
                          client_sha256=digest(src), labels=labels, archive=archive,
                          execution="UNPROVED", client_verdict_attempted=False,
                          blocked_by=helper, race_freedom="unestablished")))


if __name__ == "__main__":
    selected = Path(sys.argv[1]).resolve(strict=True)
    exercise_comparison(selected, compare(selected))
