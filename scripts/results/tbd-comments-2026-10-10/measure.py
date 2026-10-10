"""Compare saved plain-release binaries on the existing 4,500-export TBD corpus.

Requires target/earlier-bug-perf/manifest.json and the saved binaries under
/tmp/bald-more-bugs. Run with Python isolated mode from the repository root.
"""
from pathlib import Path
import hashlib
import json
import math
import os
import platform
import re
import statistics
import subprocess
import sys

root = Path.cwd()
sys.path.insert(0, str(root / "scripts"))
import bench_env
import bench_exec
import bench_manifest
import bench_stats

record = Path(__file__).resolve().parent
case = next(c for c in json.loads((root / "target/earlier-bug-perf/manifest.json").read_text())["cases"] if c["format"] == "macho-tbd")
builds = {arm: Path("/tmp/bald-more-bugs") / arm for arm in ("before", "after")}
env = bench_env.cold_link_environment()
out = Path(case["output"])

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def idle():
    commands = subprocess.check_output(["ps", "-eo", "comm="], text=True).splitlines()
    assert not {c.strip() for c in commands} & {"rustc", "clang", "clang++", "gcc", "g++", "lld-link", "valgrind", "callgrind-amd64-"}

inputs = set()
digests = {}
for arm, binary in builds.items():
    idle()
    code, diagnostic, opened = bench_manifest.trace_command_inputs([str(binary), *case["command"]], cwd=root, environment=env, trace=Path("/tmp/bald-more-bugs") / (arm + ".strace"), excluded=[out])
    assert code == 0, diagnostic
    inputs.update(opened)
    digests[arm] = sha(out)
assert len(set(digests.values())) == 1
identities = bench_manifest.file_identities(inputs)
report = {
    "baseline_commit": subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip(),
    "candidate_source_diff_sha256": hashlib.sha256(subprocess.check_output(["git", "diff", "--", "crates/bald-macho-dylib/src/lib.rs"])).hexdigest(),
    "build_command": "scripts/build-release.sh -p bald",
    "builds": {arm: {"path": str(binary), "sha256": sha(binary)} for arm, binary in builds.items()},
    "case": case,
    "host": platform.platform(),
    "host_controls": bench_manifest.linux_host_controls(),
    "filesystem": subprocess.check_output(["findmnt", "-T", str(out), "-no", "FSTYPE"], text=True).strip(),
    "environment": {key: env[key] for key in ("BALD_CACHE", "LANG", "LC_ALL", "TZ")},
    "regime": "warm inputs, fresh outputs, default fork, 4 warmup pairs then 120 AB/BA balanced rounds; same unlink before each arm",
    "load_start": os.getloadavg(),
}
sample = {arm: [] for arm in builds}
balanced = {arm: [] for arm in builds}
for pair in range(244):
    for arm in (["before", "after"] if pair % 2 == 0 else ["after", "before"]):
        idle()
        bench_exec.remove_output(out)
        ms, code, drained, diagnostic = bench_exec.run([str(builds[arm]), *case["command"]], cwd=root, environment=env)
        assert code == 0 and drained, diagnostic
        assert sha(out) == digests[arm]
        if pair >= 4:
            sample[arm].append(ms)
    if pair >= 4 and pair % 2 == 1:
        for arm in builds:
            balanced[arm].append(math.sqrt(sample[arm][-2] * sample[arm][-1]))
subprocess.run(["llvm-readobj", "--file-headers", "--sections", str(out)], check=True, stdout=subprocess.DEVNULL)
symbols = subprocess.check_output(["llvm-nm", "--extern-only", "--defined-only", str(out)], text=True)
assert set(re.findall(r"\b_((?:step\d+|extra\d+_\d+|consumer))\b", symbols)) == {"consumer"}
ratio = bench_stats.paired_ratio(balanced["after"], balanced["before"])
report.update(samples_ms=sample, balanced_rounds_ms=balanced, median_ms={arm: statistics.median(values) for arm, values in sample.items()}, before_over_after=ratio, verdict=bench_stats.verdict(ratio), identical_output_sha256=digests["after"], load_end=os.getloadavg())
print(ratio, report["verdict"], flush=True)

env["RAYON_NUM_THREADS"] = "1"
counts = {}
for arm, binary in builds.items():
    idle()
    bench_exec.remove_output(out)
    profile = Path("/tmp/bald-more-bugs") / (arm + "-recorded.callgrind")
    subprocess.run(["valgrind", "--tool=callgrind", "--callgrind-out-file=" + str(profile), str(binary), *case["command"], "--no-fork", "--threads=1"], env=env, check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    counts[arm] = int(re.search(r"^summary: (\d+)", profile.read_text(), re.M).group(1))
    annotation = subprocess.check_output(["callgrind_annotate", "--auto=no", "--inclusive=no", "--threshold=99", str(profile)], text=True, stderr=subprocess.DEVNULL)
    (record / (arm + "-instructions.txt")).write_text("\n".join(line.rstrip() for line in annotation.splitlines()).rstrip() + "\n")
report["instructions"] = {"counts": counts, "delta_percent": 100 * (counts["after"] / counts["before"] - 1), "flags": ["--no-fork", "--threads=1"], "RAYON_NUM_THREADS": "1"}
assert not bench_manifest.changed_file_identities(identities)
report["unchanged_inputs"] = True
(record / "inputs.json").write_text(json.dumps(identities, indent=2) + "\n")
(record / "measurements.json").write_text(json.dumps(report, indent=2) + "\n")
print(report["instructions"], flush=True)
