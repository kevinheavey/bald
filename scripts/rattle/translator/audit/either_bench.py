"""Check release results and time the original and translated workloads."""
from hashlib import sha256
import json
import os
from pathlib import Path
import resource
from statistics import median
import subprocess
import sys
import tempfile
import time

from native_release import compiler
from verified import ROOT, TARGET, WORKSPACE, package, tree_hash


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def checked(run):
    manifest = json.loads((run / "invocation.json").read_bytes())
    path = run / "comparison.json"
    if (manifest["status"] != "succeeded" or manifest["id"] != run.name
            or manifest["args"][0] != "compare" or digest(path) != manifest["sha256"][path.name]):
        raise ValueError("missing or changed release comparison")
    info = json.loads(path.read_bytes())
    driver = ROOT / "audit/either/perf.rs"
    if (not info["matched"] or info["target"] != TARGET or info["profile"]["name"] != "release"
            or info["profile"]["debug_assertions"] or digest(driver) != info["driver_sha256"]
            or not info["dispatch"]["concrete"]):
        raise ValueError("expected release comparison with checked forwarding")
    unit = info["units"]["either"]
    if tree_hash(package(unit["label"], "either") / "src") != unit["staged_sha256"]:
        raise ValueError("staged library changed")
    label = info["commands"][-1]["argv"][-1]
    staged = package(label, "driver_compare")
    binary = WORKSPACE / "bazel-bin" / label.removeprefix("//") / "driver_compare"
    if (digest(staged / "src/main.rs") != info["dispatch"]["sha256"]
            or digest(binary) != info["executables"]["rattle"]["sha256"]
            or not binary.with_suffix(".verdict").is_file()):
        raise ValueError("stale executable or verdict")
    return driver, binary, info["units"], info["runs"]["rust"][0]["stdout"]["sha256"]


def cpu_ns():
    r = resource.getrusage(resource.RUSAGE_CHILDREN)
    return round(1e9 * (r.ru_utime + r.ru_stime))


def measure(run):
    driver, translated, units, expected = checked(run)
    with tempfile.TemporaryDirectory() as tmp:
        native = Path(tmp) / "original"
        args = compiler(["either"], ["either"], expected=units)
        subprocess.run([*args, driver, "-o", native], check=True)
        cpu = min(os.sched_getaffinity(0))
        os.sched_setaffinity(0, {cpu})
        programs = [native, translated]
        outputs = [subprocess.check_output(exe) for exe in programs]
        if any(sha256(output).hexdigest() != expected for output in outputs):
            raise ValueError("Cargo or Rattle workload changed")
        lines = outputs[0].splitlines(keepends=True)
        if len(lines) != 5 or lines[0].split()[1] != lines[1].split()[1]:
            raise ValueError("missing cases or range checksum mismatch")
        print(json.dumps({"cpu": cpu, "run": run.name, "binary_sha256": [digest(b) for b in programs]}))
        for index, answer in enumerate(lines, 1):
            samples = [[], []]
            for i in range(13):
                for k in ([0, 1] if i % 2 else [1, 0]):
                    start_cpu = cpu_ns()
                    start = time.monotonic_ns()
                    result = subprocess.run([programs[k], *(["x"] * index)], capture_output=True, check=True)
                    wall = time.monotonic_ns() - start
                    elapsed = cpu_ns() - start_cpu
                    if result.stderr or result.stdout != answer:
                        raise ValueError(f"unexpected result for {answer!r}")
                    if i:
                        samples[k].append((elapsed, wall))
            print(json.dumps({"case": answer.split()[0].decode(), "cpu_wall_ns": samples,
                              "medians_ms": [[median(x[j] for x in s) / 1e6 for j in range(2)] for s in samples],
                              "paired_ratios": [median(b[j] / a[j] for a, b in zip(*samples, strict=True))
                                                for j in range(2)]}), flush=True)


if __name__ == "__main__":
    measure(Path(sys.argv[1]).resolve(strict=True))
