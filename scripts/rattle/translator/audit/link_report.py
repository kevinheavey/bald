"""Aggregate independent runs of link_workload without losing the paired order."""
import argparse
import hashlib
import json
from pathlib import Path
from statistics import median, quantiles

from link_workload import CASES, DYNAMIC, TIMED


METRICS = ("wall_ns", "cpu_ns", "peak_kib")
PAIRS = [("rust", "native"), ("rattle", "native"), ("joined", "native"),
         ("rattle", "rust"), ("joined", "rattle")]


def matching(values, label):
    first, *rest = values
    if any(value != first for value in rest):
        raise ValueError(f"{label} differs between runs")
    return first


def interval(values):
    q1, q2, q3 = quantiles(values, n=4, method="inclusive")
    return dict(median=q2, q1=q1, q3=q3)


def validate_timing(record, workers):
    if len(set(record["cpus"])) != workers or len(record["cpus"]) != workers:
        raise ValueError("incorrect affinity")
    rows = record["observations"]
    if set(rows) != set(TIMED):
        raise ValueError("missing or unexpected image")
    for image, samples in rows.items():
        if len(samples) != 16:
            raise ValueError("incomplete series")
        for key in METRICS:
            data = [sample[key] for sample in samples]
            if any(type(x) is not int or x <= 0 for x in data):
                raise ValueError("invalid sample")
            ratios = [x / y[key] for x, y in zip(data, rows["native"], strict=True)]
            if (record["median"][image][key] != median(data)
                    or record["paired_vs_native"][image][key] != round(median(ratios), 4)):
                raise ValueError("series disagrees with recorded statistics")


def validate(record, workers):
    validate_timing(record, workers)
    if set(record["allocator"]) != set(DYNAMIC) or any(len(samples) != 3 for samples in record["allocator"].values()):
        raise ValueError("missing allocation counter")


def timing(records, workers):
    for row in records:
        validate_timing(row, workers)
    series = [r["observations"] for r in records]
    if len(set(json.dumps(v, sort_keys=True) for v in series)) != len(series):
        raise ValueError("repeated timing series")
    result = {"cpus": matching([r["cpus"] for r in records], "affinity"),
              "samples_per_image": len(series) * 16, "absolute": {}, "paired": {}}
    for image in TIMED:
        result["absolute"][image] = {
            key: interval([s[key] for trial in series for s in trial[image]]) for key in METRICS
        }
    for image, reference in PAIRS:
        block = {}
        for key in METRICS:
            ratios = [
                [a[key] / b[key] for a, b in zip(trial[image], trial[reference], strict=True)]
                for trial in series
            ]
            combined = [r for trial in ratios for r in trial]
            block[key] = dict(interval(combined), runs=list(map(median, ratios)),
                              greater=sum(r > 1 for r in combined))
        result["paired"][image + "/" + reference] = block
    return result


def estimate(records, workers):
    for row in records:
        validate(row, workers)
    result = timing(records, workers)
    result["allocator"] = {}
    for image in DYNAMIC:
        rows = [s for row in records for s in row["allocator"][image]]
        if any(r["failed"] != 0 for r in rows):
            raise ValueError("allocation failure in counter run")
        totals = {k: [row[k] for row in rows] for k in rows[0] if k != "producer"}
        totals.update({k: [row["producer"][k] for row in rows] for k in rows[0]["producer"]})
        result["allocator"][image] = {
            key: dict(min=min(v), median=median(v), max=max(v)) for key, v in totals.items()
        }
    return result


def aggregate(paths):
    if len(paths) < 2 or len(set(p.resolve() for p in paths)) != len(paths):
        raise ValueError("provide at least two independent runs")
    inputs = matching([(p / "inputs.json").read_bytes() for p in paths], "build manifest")
    report = {"manifest_sha256": hashlib.sha256(inputs).hexdigest(), "workloads": {}}
    for label, members, rows, gap in CASES:
        data = [json.loads((p / (label + ".json")).read_bytes()) for p in paths]
        same = ["output", "input_bytes", "members", "sites", "gap"]
        if label == "small":
            same.extend(("errors", "other"))
        result = {k: matching([d[k] for d in data], label + " " + k) for k in same}
        if (result["members"], result["sites"], result["gap"]) != (members, members * rows, gap):
            raise ValueError(f"{label} inputs changed")
        if label == "small":
            observed = matching([d["embedded"]["observed"] for d in data], "repeated releases")
            if observed["retained_at_exit"] or observed["encode"] != observed["release"]:
                raise ValueError("leaked embedded output")
            result["embedded"] = observed
        for workers in (1, 2, 4):
            result[str(workers)] = estimate([d[str(workers)] for d in data], workers)
        report["workloads"][label] = result
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", nargs="+", type=Path)
    print(json.dumps(aggregate(parser.parse_args().report), indent=2, sort_keys=True))
