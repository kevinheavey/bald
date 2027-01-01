"""Ask once for all selected byte-client theorems, then compare separate hosted images.

Each client keeps its own release graph, Rust reference, strict library target
and runtime image. A single Bazel invocation avoids rerunning a failed proof of
a dependency for every one of its importers. Only the aggregate build has an
exit status. The individual diagnostics belong to the actions named by Bazel.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile

import byte_strings as audit
import research
from verified import WORKSPACE, package, tree_hash


def strict(group, targets):
    before = tree_hash(group)
    compiler = WORKSPACE / "build/rattle"
    digest = sha256(compiler.read_bytes()).hexdigest()
    cmd = ["bazel", "build", "--keep_going", "--jobs=1", *sorted(targets)]
    result = subprocess.run(cmd, cwd=WORKSPACE, capture_output=True, text=True)
    if tree_hash(group) != before or sha256(compiler.read_bytes()).hexdigest() != digest:
        raise RuntimeError("changed byte proof inputs")
    diagnostics = research.failures(result.stderr) if result.returncode else {}
    for line in result.stderr.splitlines():
        if line.startswith(("ERROR:", "error:", "found ")):
            print(line)
    print(json.dumps(dict(strict_targets=targets, all_libraries_passed=not result.returncode,
                          inputs=before, compiler=digest, diagnostics=diagnostics,
                          executable_verdict_attempted=False)), flush=True)
    return before


def select(path, folder, reference, name):
    entry = reference["cases"][name]
    selected = audit.inputs(path, reference, [name])
    source = audit.client(folder, name, entry)
    labels = selected["labels"]
    for dep, label in labels.items():
        package(label, dep)
    return selected, source, [labels[dep] for dep in entry["libraries"]]


def batch(path, folder, reference, cases):
    if (not cases or len(cases) != len(set(cases))
            or any(not n.isidentifier() or n not in reference["cases"] for n in cases)):
        raise ValueError("expected distinct known byte clients")
    failures = []
    with tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="byte_group_") as tmp:
        group = Path(tmp)
        targets = {}
        clients = {}
        for name in cases:
            selected, source, deps = select(path, folder, reference, name)
            print(json.dumps(dict(case=name, mir=selected, rust_repetitions=2)), flush=True)
            for dep in ["bstr", *reference["cases"][name]["libraries"]]:
                if dep == "bstr" or dep in selected["clients"]:
                    targets[selected["labels"][dep]] = "provider" if dep == "bstr" else "consumer"
            audit.driver_library(group, name, source["client"], deps)
            targets[f"//{group.name}/{name}"] = "driver"
            clients[name] = selected, source, deps
        stamp = strict(group, targets)
        for name, (selected, source, deps) in clients.items():
            if tree_hash(group) != stamp or select(path, folder, reference, name) != clients[name]:
                raise RuntimeError("changed graph after byte proof attempt")
            try:
                with tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="byte_image_") as stage:
                    binary = audit.hosted_image(Path(stage), group / name, source["client"], deps)
                    audit.compare_image(Path(stage), binary, path, folder, reference, name, selected, source)
            except (ValueError, RuntimeError, OSError, subprocess.SubprocessError) as error:
                print(json.dumps(dict(case=name, comparison_error=str(error))), flush=True)
                failures.append(name)
        if tree_hash(group) != stamp:
            raise RuntimeError("changed strict byte clients during execution")
    if failures:
        raise RuntimeError(f"failed byte comparisons: {', '.join(failures)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path)
    parser.add_argument("cases", nargs="*")
    options = parser.parse_args()
    cases = options.cases or audit.DIRECT
    direct = all(name in audit.DIRECT for name in cases)
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp) / "clients"
        reference = audit.checked_reference(folder, direct=direct, clients=() if direct else cases)
        batch(options.run.resolve(strict=True), folder, reference, cases)


if __name__ == "__main__":
    main()
