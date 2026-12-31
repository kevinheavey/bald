"""Compile the unaltered scheduler against the reviewed two-word queue experiment.

The one unsafe JobWords declaration belongs to this scratch build alone.
Generation, type checking and proof are separate questions. In particular
--output_groups=code only asks whether stock Rattle accepts the source.
"""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import job_queue as queue
from measure import digest
from verified import ROOT, WORKSPACE, generation, package, report, tree_hash

# Reviewed source and the same file with an explicit empty capture on id.
JOBS = {
    "35b81df41942544b00c0470303a15bf15e40dc274696e9c2035aca9a898759b0",
    "448ff52fc24d7f6e00634aaf6b1f581db2589722f33032c21383d72a40049f37",
}
PAYLOAD = """
// SAFETY: this JobRef has exactly two initialized pointer fields, no
// padding, and no destructor. A speculative pair is never executed.
unsafe impl crossbeam_deque::JobWords for JobRef {}
const _: () = {
    assert!(std::mem::size_of::<JobRef>() == 16);
    assert!(std::mem::align_of::<JobRef>() == 8);
    assert!(std::mem::size_of::<unsafe fn(*const ())>() == 8);
    assert!(std::mem::size_of::<*const ()>() == 8);
};
"""


def prepare(run, folder, reach):
    graph = generation(run, ["bald-par"])
    result = report(reach, "reach")
    labels = {}
    for dep in queue.DEPS:
        if result["expected_units"][dep]["profile"]["name"] != "release":
            raise ValueError("required Bald release projection missing")
        label = result["labels"][dep]
        package(label, dep)
        labels[dep] = label
    source, _ = queue.original(result["expected_units"])
    for key in ["crossbeam_deque", "rayon_core", "rayon", "bald-par"]:
        name = key.replace("-", "_")
        dest = folder / name
        src = package(graph[key]["label"], name)
        if key == "crossbeam_deque":
            queue.adapt(source, graph, dest)
        else:
            shutil.copytree(src / "src", dest / "src")
        if key == "rayon_core":
            job = dest / "src/job.rs"
            if digest(job) not in JOBS:
                raise ValueError("re-review the JobRef representation")
            job.write_text(job.read_text() + PAYLOAD)
        build = (src / "BUILD.bazel").read_text()
        for dep, label in labels.items():
            if dep in graph[key]["dependencies"]:
                old = '"' + graph[dep]["label"] + '"'
                if build.count(old) != 1:
                    raise ValueError("expected exactly one dependency on " + dep)
                build = build.replace(old, '"' + label + '"')
        (dest / "BUILD.bazel").write_text(build)
        labels[key] = f"//{folder.name}/{name}"
        print(name, "generated", tree_hash(src / "src"), "probe", tree_hash(dest / "src"), flush=True)
    return labels["bald-par"]


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="scheduler_") as scratch:
        target = prepare(Path(sys.argv[1]), Path(scratch), Path(sys.argv[2]).resolve(strict=True))
        cmd = ["bazel", "build", "--jobs=2", "--output_groups=code", target]
        raise SystemExit(subprocess.run(cmd, cwd=WORKSPACE).returncode)
