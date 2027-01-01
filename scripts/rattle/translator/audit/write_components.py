"""Independent generated memory library without a Rayon dependency.

Invoked by cell_union::clients::memory_components_in_rattle. The Rust
host checks the reference first. This path uses a standalone Lazy in
place of the scheduler-facing client and makes no foreign calls.
"""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from measure import digest
import research
import verified


def run(root):
    inputs = root / "libraries.json"
    labels = json.loads(inputs.read_bytes())
    driver = root / "workload.rs"
    source = driver.read_bytes()
    if not {"write_components", "rt_vec_parts", "rt_initialized"}.issubset(labels):
        raise ValueError("missing memory components")
    for name, label in labels.items():
        verified.package(label, name)
    with tempfile.TemporaryDirectory(prefix="memory_", dir=verified.WORKSPACE) as directory:
        binary, proved = research.binary(Path(directory), "memory", source, list(labels.values()))
        sha = digest(binary)
        if (sha != digest(binary.with_suffix(".verdict" if proved else ".unproved"))
                or binary.with_suffix(".unproved" if proved else ".verdict").exists()):
            raise ValueError("ambiguous memory image")
        for _ in range(3):
            result = subprocess.run([binary], capture_output=True, timeout=120)
            if result.returncode or result.stdout != b"memory checks passed\n" or result.stderr:
                raise ValueError(result)
        print("memory", "verdict" if proved else "UNPROVED", sha, flush=True)
        if sha != digest(binary):
            raise ValueError("memory image changed")
    for name, label in labels.items():
        verified.package(label, name)
    if source != driver.read_bytes() or labels != json.loads(inputs.read_bytes()):
        raise ValueError("memory inputs changed")


if __name__ == "__main__":
    run(Path(sys.argv[1]))
