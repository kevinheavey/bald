"""Check the release comparison, then time the two drivers against one corpus."""
from hashlib import sha256
import json
import os
from pathlib import Path
import resource
import statistics
import subprocess
import sys
import tempfile
import time

from native_release import compiler
from verified import ROOT, TARGET, WORKSPACE, package, tree_hash


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def checked(run, data):
    manifest = json.loads((run / "invocation.json").read_bytes())
    if manifest["status"] != "succeeded" or manifest["id"] != run.name:
        raise ValueError("incomplete run")
    report = run / "comparison.json"
    if digest(report) != manifest["sha256"][report.name]:
        raise ValueError("changed comparison")
    info = json.loads(report.read_bytes())
    driver = ROOT / "fixtures/demangle_bench.rs"
    if (not info["matched"] or info["target"] != TARGET or info["profile"]["name"] != "release"
            or info["profile"]["debug_assertions"] or digest(driver) != info["driver_sha256"]
            or sha256(data).hexdigest() != info["stdin"]["sha256"]):
        raise ValueError("expected matching release corpus and driver")
    for name, unit in info["units"].items():
        if tree_hash(package(unit["label"], name) / "src") != unit["staged_sha256"]:
            raise ValueError(f"staged dependency changed: {name}")
    label = info["commands"][-1]["argv"][-1]
    staged = package(label, "driver_compare")
    binary = WORKSPACE / "bazel-bin" / label.removeprefix("//") / "driver_compare"
    if (digest(staged / "src/main.rs") != digest(driver)
            or digest(binary) != info["executables"]["rattle"]["sha256"]):
        raise ValueError("stale executable")
    return driver, binary, info["units"], info["runs"]["rust"][0]["stdout"]["sha256"]


def measure(run, data):
    driver, translated, units, expected = checked(run, data)
    with tempfile.TemporaryDirectory() as tmp:
        native = Path(tmp) / "original"
        args = compiler(["bald-demangle"], ["bald_demangle"], expected=units)
        subprocess.run([*args, driver, "-o", native], check=True)
        programs = [native, translated]
        cpu = min(os.sched_getaffinity(0))
        os.sched_setaffinity(0, {cpu})
        samples = [[], []]
        for i in range(17):
            for k in ([1, 0] if i % 2 else [0, 1]):
                before = resource.getrusage(resource.RUSAGE_CHILDREN)
                start = time.perf_counter()
                result = subprocess.run([programs[k]], input=data, capture_output=True, check=True)
                elapsed = time.perf_counter() - start
                after = resource.getrusage(resource.RUSAGE_CHILDREN)
                cost = after.ru_utime + after.ru_stime - before.ru_utime - before.ru_stime
                if result.stderr or sha256(result.stdout).hexdigest() != expected:
                    raise ValueError("unexpected result")
                if i:
                    samples[k].append((elapsed, cost))
        print(json.dumps({"cpu": cpu, "samples_seconds": samples, "native_sha256": digest(native)}))
        for j, key in enumerate(["wall", "cpu"]):
            print(key, "median seconds Rust and Rattle", [statistics.median(x[j] for x in s) for s in samples],
                  "median paired ratio", statistics.median(b[j]/a[j] for a,b in zip(*samples, strict=True)))


if __name__ == "__main__":
    measure(Path(sys.argv[1]).resolve(strict=True), Path(sys.argv[2]).read_bytes())
