"""Trace the worker stacks in a completed stack_work.rs comparison on x86-64 Linux."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import tempfile

from verified import ROOT, TARGET, WORKSPACE, package, tree_hash

REQUESTS = [2 << 20, 4 << 20, 8 << 20] * 18
DRIVER = "fixtures/stack_work.rs"
COMMAND = ["compare", "bald-stack-work", DRIVER]


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def verify_comparison(path):
    run = path.resolve(strict=True)
    manifest = json.loads((run / "invocation.json").read_bytes())
    if manifest["status"] != "succeeded" or manifest["args"] != COMMAND or manifest["id"] != run.name:
        raise RuntimeError(f"expected a successful ./run {' '.join(COMMAND)}")
    for name in ("plan.json", "comparison.json"):
        if digest(run / name) != manifest["sha256"][name]:
            raise RuntimeError(f"stale {name}")
    plan = json.loads((run / "plan.json").read_bytes())["packages"]["bald-stack-work"]
    comparison = json.loads((run / "comparison.json").read_bytes())
    lib = package(plan["label"], "bald_stack_work")
    source = ROOT.parents[2] / "crates/bald-stack-work/src"
    if (not comparison["matched"] or comparison["target"] != TARGET
            or comparison["library"] != plan["label"] or plan["classification"] != "experimental"
            or digest(ROOT / DRIVER) != comparison["driver_sha256"]
            or tree_hash(source) != comparison["original_sha256"]
            or tree_hash(lib / "src") != comparison["staged_sha256"]):
        raise RuntimeError("stale or incorrect stack work comparison")
    label = comparison["commands"][-1]["argv"][-1]
    driver = package(label, "driver_compare")
    if digest(driver / "src/main.rs") != comparison["driver_sha256"]:
        raise RuntimeError("staged driver changed")
    path = WORKSPACE / "bazel-bin" / label.removeprefix("//") / "driver_compare"
    if digest(path) != comparison["executables"]["rattle"]["sha256"]:
        raise RuntimeError("Rattle executable changed")
    return path, comparison["runs"]["rust"][0]["stdout"]["sha256"]


def verify_stacks(lines):
    # This pinned runtime adds two low pages and one high page to this
    # executable's worker regions. A default-sized region may be reused.
    regions = {}
    failed = 0
    starts = []
    pending = None
    for line in lines:
        if "MAP_STACK" in line:
            mapping = re.fullmatch(r"mmap\(NULL, (\d+), .*MAP_STACK.*\)\s+= (.+)", line)
            if not mapping or pending is not None:
                raise RuntimeError(f"unexpected mapping {line}")
            size, address = mapping.groups()
            if address.startswith("-1 ENOMEM") and int(size) > 1 << 46 and not starts:
                failed += 1
                continue
            if not address.startswith("0x"):
                raise RuntimeError(f"unexpected mapping failure {line}")
            top = int(address, 16) + int(size) - 4096
            pending = top
            regions[top] = int(size) - 3 * 4096
        if line.startswith("clone"):
            child = re.fullmatch(r"clone\(child_stack=(0x[0-9a-f]+), flags=.*CLONE_THREAD.*\)\s+= [1-9]\d*", line)
            if not child:
                raise RuntimeError(f"unexpected clone {line}")
            top = int(child.group(1), 16)
            if top not in regions or (pending is not None and pending != top):
                raise RuntimeError("clone did not use the selected stack")
            starts.append(regions[top])
            pending = None
    if not failed or pending is not None or starts != REQUESTS:
        raise RuntimeError(f"unexpected stack sequence after {failed} refusals: {starts}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path, nargs="?", default=ROOT / "target/selection")
    args = parser.parse_args()
    executable, expected = verify_comparison(args.run)
    with tempfile.TemporaryDirectory() as tmp:
        # Only the parent makes these requests. Omitting -f avoids
        # interleaved and split syscalls from simultaneous child exits.
        trace = Path(tmp) / "worker.trace"
        output = subprocess.run(
            ["strace", "-o", trace, "-e", "mmap,clone,clone3", executable.resolve()],
            check=True, capture_output=True, cwd=tmp,
        )
        if output.stderr or sha256(output.stdout).hexdigest() != expected:
            raise RuntimeError("tracing changed the comparison output")
        verify_stacks(trace.read_text().splitlines())
    print("Verified failed stack allocation and 54 worker starts at 2, 4 and 8 MiB")


if __name__ == "__main__":
    main()
