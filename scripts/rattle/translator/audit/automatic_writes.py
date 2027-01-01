"""Nested writes through the automatically reduced Mach-O release worker.

Keep the ordinary comparison's refusal. Only the separate runtime
experiment links the native volatile operations without a proof.
"""
import argparse
from pathlib import Path
import os
import subprocess
import tempfile

import application
import automatic_iterators as iterators
from measure import digest, measure
import parallel_rattle as writes
import research
from verified import ROOT, TARGET, WORKSPACE, completed, package, tree_hash
import volatile_pool as pool

WORKER = "bald-parallel-write"
GRAPH = {**iterators.GRAPH, WORKER: ["bald-par", "rayon"]}
NAME = "nested_writes"
CLIENT = ROOT / "fixtures/reach" / (NAME + ".rs")
EXPECTED = b"nested writes checked\n"
HINTS = {
    WORKER: [["prefetch_t0", "prefetch_t0::{constant#0}"], ["prefetch_read_at"], ["prefetch_read"]],
    "bald-input-types": [["ObjectFile::<'link>::prefetch_section_header"]],
}


def check_removals(libraries):
    found = {}
    for key, detail in libraries.items():
        cuts = [c for c in detail.get("candidates", []) if c["reason"] == "unused inline prefetch family"]
        if not cuts:
            continue
        if (detail["decision"] != "application subset" or cuts != detail["candidates"]
                or any(c["source"] != "lib.rs" for c in cuts)):
            raise ValueError("rejected or mixed prefetch reduction")
        found[key] = [[owner.split(":", 2)[2] for owner in c["owners"]] for c in cuts]
    if found != HINTS:
        raise ValueError("review the changed prefetch family")


def check_consumers(references):
    # Expression references in the original build include unreachable
    # bodies. The nested client exercises narrow ranges only. A proof of
    # disjoint leaf ranges would say nothing about the whole-slice sites.
    hints, whole, ranges = set(), set(), set()
    for unit, targets in references.items():
        for target in targets:
            path = target.split(":", 2)[2]
            if path in ("bald_parallel_write::prefetch_read", "bald_parallel_write::prefetch_read_at"):
                hints.add((unit, path))
            elif path == "bald_parallel_write::SharedMut::<'a, T>::as_mut_slice":
                whole.add(unit)
            elif path == "bald_parallel_write::SharedMut::<'a, T>::range":
                ranges.add(unit)
    if hints != {("bald_input_types", "bald_parallel_write::prefetch_read")}:
        raise ValueError("changed prefetch references")
    if whole != {"bald_macho_loh", "bald_macho_finish_relocate"} or ranges != {"bald_macho_link_image"}:
        raise ValueError("review the changed whole-slice or range consumers")
    return sorted(whole)


def inputs(reach, run):
    app, read, entries, expected = application.survey(reach, GRAPH, application="bald-macho")
    report = read("report.json")
    tools = app["tools"]
    check_removals(report["libraries"])
    whole = check_consumers(report["libraries"][WORKER]["consumer_references"])
    if (app["status"] != "failed"
            or tools["rustc"] != subprocess.check_output(["rustc", "-Vv"], text=True).strip()
            or tools["reach_adapter_sha256"] != digest(ROOT / "compiler/reach.rs")
            or tools["widths_sha256"] != digest(ROOT / "compiler/widths.rs")
            or tools["rattle_sha256"] != digest(WORKSPACE / "build/rattle")):
        raise ValueError("expected the same compiler and observer as the Mach-O survey")
    labels = {k.replace("-", "_"): v["label"] for k, v in entries.items()}
    layouts = writes.published_layouts(report, labels)
    worker = package(labels[writes.WORKER], writes.WORKER)
    source = (worker / "src/lib.rs").read_text()
    if (any(name in source for name in ("_mm_prefetch", "prefetch_read", writes.SYMBOL))
            or "fn prefetch_ahead(" not in source or "fn set_prefetch_ahead(" not in source):
        raise ValueError("unexpected generated prefetch surface")
    _, helper, archive = pool.check_dependencies(read, entries, tools["rustc"])
    store = writes.check_store(labels[writes.WORKER], read("byte-store-probe.json"), tools["rustc"])
    manifest, checked = completed(run, ["compare", str(reach), str(CLIENT)])
    result = checked("comparison.json")
    src = CLIENT.read_bytes()
    selection = result["application_subset"]
    if (manifest["status"] != "failed" or result["matched"] is not False or result["commands"]
            or result["application_capture"] != str(reach) or result["target"] != TARGET
            or result["profile"]["name"] != "release" or selection["application_status"] != "failed"
            or selection["scope"] != "client only" or selection["packages"] != sorted(GRAPH)
            or selection["roots"] != ["bald-par", WORKER, "rayon"]
            or any(r["driver_sha256"] != iterators.digest(src) for r in (selection, result))
            or set(result["units"]) != set(expected)
            or result["blocked"] != dict(unit=pool.QUEUE, reason="native input requires an explicit ABI and contract review")):
        raise ValueError("expected the ordinary comparison to stop for volatile queue review")
    for key, label in labels.items():
        record = result["units"][key]
        if (record["label"] != label or record["staged_sha256"] != tree_hash(package(label, key) / "src")
                or any(record[k] != expected[key][k] for k in ("features", "package_id", "original_sha256"))):
            raise ValueError(f"changed comparison inputs for {key}")
    return labels, expected, layouts, helper, archive, store, whole, src


def observer(folder):
    library = Path(subprocess.check_output(["rustc", "--print", "sysroot"], text=True).strip()) / "lib"
    binary = folder / "observe"
    subprocess.run(["rustc", "--edition=2024", ROOT / "compiler/reach.rs", "-L", library,
                    "-C", f"link-arg=-Wl,-rpath,{library}", "-o", binary],
                   env=dict(os.environ, RUSTC_BOOTSTRAP="1"), check=True)
    return binary


def exercise(programs, bench):
    for width in (1, 2, 4):
        for mode in ("plain", "counted"):
            args = [str(width), mode, "8"]
            for _ in range(2):
                for path in programs.values():
                    result = subprocess.run([path, *args], capture_output=True, timeout=120)
                    if result.returncode or result.stdout != EXPECTED or result.stderr:
                        raise RuntimeError(result)
            print(width, mode, "nested writes checked twice", flush=True)
            if bench:
                measure(programs, EXPECTED, args=args, workers=width)


def audit(reach, bench):
    run = iterators.compare(reach, CLIENT)
    snapshot = inputs(reach, run)
    labels, expected, layouts, helper, _, _, whole, src = snapshot
    print("Whole-slice callers outside this client", whole, flush=True)
    with (tempfile.TemporaryDirectory() as tmp,
          tempfile.TemporaryDirectory(prefix="nested_", dir=WORKSPACE) as folder):
        root = Path(tmp)
        reference = writes.observed_reference(root, NAME, src, expected, observer(root), layouts)
        strict = research.bazel(helper, check=False)
        if not strict.returncode:
            raise RuntimeError("review successful volatile proof before testing clients")
        pool.check_proof(helper, strict.stderr)
        deps = [labels[key] for key in (writes.WORKER, *writes.COMMON)]
        native = research.trial(Path(folder), NAME, src, deps, strict.stderr,
                                tree_hash(package(helper, "rt_volatile")), checked=helper, foreign=True)
        programs = {"rust": reference, "unproved": native}
        before = [digest(path) for path in programs.values()]
        writes.inspect(native, NAME)
        exercise(programs, bench)
        if before != [digest(path) for path in programs.values()] or inputs(reach, run) != snapshot:
            raise RuntimeError("changed worker code, client or release inputs")
    print(reach.name, run.name, "automatic nested writes passed, UNPROVED")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("capture", type=Path)
    parser.add_argument("--bench", action="store_true")
    args = parser.parse_args()
    audit(args.capture.resolve(strict=True), args.bench)
