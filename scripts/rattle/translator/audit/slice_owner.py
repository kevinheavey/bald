"""Compare the release fixture in the storage_application_graph test.

The fixture includes a foreign System allocator, so the general compare
command deliberately refuses it. Check that dependency independently and
keep the runtime experiment separate from the verdict.
"""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from research import bazel, trial
from system_alloc import ENTRY
from verified import ROOT, TARGET, WORKSPACE, package, tree_hash

EXPECTED = b"alloc 3 4 6\ntable 4192256 5121\n2 12 9 0\n"
CLIENT = ROOT / "fixtures/reach/slice_owner.rs"
LIBRARIES = {"allocator_api2", "equivalent", "foldhash", "hashbrown", "tables"}


def inputs(root):
    app = root / "consumer"
    reports = root / "reports"
    report = json.loads((reports / "report.json").read_bytes())
    probes = json.loads((reports / "probes.json").read_bytes())
    labels = report["labels"]
    if (report["application"] != "consumer" or report["validated"] is not True
            or report.get("storage_refusals") or set(labels) != LIBRARIES
            or probes != {k: {"stage": "passed MIR"} for k in LIBRARIES}
            or report["flags"] != ["--release", "--bin", "consumer"]):
        raise ValueError("incomplete release capture")
    source = (app / "tables/src/lib.rs").read_bytes()
    main = (app / "src/main.rs").read_bytes()
    if source != CLIENT.read_bytes() or main != b"fn main(){tables::run();}":
        raise ValueError("changed application fixture")
    paths = {k: package(label, k) for k, label in labels.items()}
    provider = report["libraries"]["allocator_api2"]["layout"]
    systems = []
    for name in ["allocator_api2", "tables"]:
        unit = report["libraries"][name]
        edit = unit["layout"]
        if (unit["layout_validated"] is not True or edit["rule"] != "allocator-backed slice ownership"
                or edit["owner"] != provider["owner"] or edit["provider"] != "allocator_api2"
                or edit["roles"]["raw_transfers"] != int(name == "allocator_api2")):
            raise ValueError("unchecked or separate ownership edits")
        systems.append(json.loads((paths[name] / "system-dependency.json").read_bytes())["library"])
    if len(set(systems)) != 1:
        raise ValueError("distinct System allocators")
    system = package(systems[0], "rt_system")
    status = json.loads((reports / "system-probe.json").read_bytes())
    if status != {"label": systems[0], "status": {"stage": "passed MIR"}}:
        raise ValueError("unchecked system allocator helper")
    native = json.loads((system / "native.json").read_bytes())
    if native["rustc"] != subprocess.check_output(["rustc", "-Vv"], text=True).strip():
        raise ValueError("allocator compiler changed")
    return labels, systems[0], main, sha256(source).hexdigest(), tree_hash(app)


def run(root):
    evidence = inputs(root)
    labels, system, main, digest, _ = evidence
    with (tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="slice_table_") as tmp,
          tempfile.TemporaryDirectory() as build):
        stage = Path(tmp)
        subprocess.run(["cargo", "build", "--offline", "--locked", "--release", "-j1", "--bin", "consumer",
                        "--target", TARGET, "--target-dir", build], cwd=root / "consumer", check=True)
        original = Path(build) / TARGET / "release/consumer"
        strict = bazel(system, check=False)
        errors = [s for s in strict.stderr.splitlines() if s.startswith("error:")]
        expected = [f"error: a proved function uses `rt_system::{f}`, which is foreign and unsafe" for f in ENTRY]
        if strict.returncode == 0 or sorted(errors) != sorted(expected):
            raise RuntimeError("review System obligations\n" + strict.stderr[-2000:])
        target = trial(stage, "check_table", main, [labels["tables"]], strict.stderr,
                       tree_hash(package(system, "rt_system")), checked=system, foreign=True)
        for image in [original, target]:
            for _ in range(2):
                result = subprocess.run([image], cwd=build, capture_output=True, timeout=60, check=True)
                if result.stdout != EXPECTED or result.stderr:
                    raise ValueError((image, result.stdout, result.stderr))
        if inputs(root) != evidence:
            raise ValueError("changed capture during comparison")
        print(json.dumps(dict(client_sha256=digest, labels=labels, repetitions=2, execution="UNPROVED",
                              client_verdict_attempted=False, output=EXPECTED.decode().splitlines())))


if __name__ == "__main__":
    run(Path(sys.argv[1]).resolve(strict=True))
