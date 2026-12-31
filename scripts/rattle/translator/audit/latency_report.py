"""Aggregate matched startup, plain ELF and RELR link measurements."""
import argparse
import json
from pathlib import Path

from link_latency import MODES, differences, schedule
from link_report import PAIRS, interval, matching
from link_workload import CASES, TIMED


def validate_samples(record, workers, cases):
    cpus = record["cpus"]
    if len(cpus) != workers or len(set(cpus)) != workers:
        raise ValueError("wrong number of assigned cores")
    order = [[list(images), list(modes)] for images, modes in schedule(cases)]
    if record["order"] != order:
        raise ValueError("unbalanced run order")
    for row, (images, modes) in zip(record["samples"], order, strict=True):
        if list(row) != modes:
            raise ValueError("wrong measurement order")
        for mode in modes:
            if list(row[mode]) != images:
                raise ValueError("wrong executable order")
            for sample in row[mode].values():
                if (any(type(sample[k]) is not int or sample[k] < 0
                        for k in ("cpu_ns", "wall_ns", "peak_kib", "minor_faults", "major_faults"))
                        or not sample["wall_ns"] or not sample["peak_kib"]
                        or (mode != "version" and not sample["cpu_ns"])):
                    raise ValueError("invalid timing or memory measurement")


def validate(record, workers):
    validate_samples(record, workers, MODES)
    if record["differences"] != differences(record["samples"]):
        raise ValueError("measurement summary disagrees with observations")
    off, on = (record["outputs"][name] for name in ("plain", "packed"))
    if off["trace"] or not on["trace"]["settled"] or off["sha256"] == on["sha256"]:
        raise ValueError("missing packed or unpacked control")


def population(values):
    return dict(interval(values), higher=sum(value > 0 for value in values), count=len(values))


def usable(row, mode, metric):
    # wait4 occasionally records zero CPU time for a short-lived --version.
    # Drop only the paired startup CPU observation. Keep every actual link,
    # the startup wall clock and the raw input, and publish how often it happened.
    if mode == "version" and metric == "cpu_ns":
        return all(row[mode][name][metric] > 0 for name in TIMED)
    return True


def paired(rows, image, base, metric, modes=MODES, contrasts=(("packed", "plain"),)):
    # Difference within each measurement pair, followed by a second paired
    # difference. Subtracting unrelated medians gives a different answer.
    def delta(row, mode):
        return row[mode][image][metric] - row[mode][base][metric]

    deltas = {mode: [delta(r, mode) for r in rows if usable(r, mode, metric)] for mode in modes}
    for high, low in contrasts:
        deltas[f"{high}_minus_{low}"] = [delta(r, high) - delta(r, low) for r in rows
                                        if usable(r, high, metric) and usable(r, low, metric)]
    return {mode: population(values) for mode, values in deltas.items()}


def aggregate(folders):
    if not folders or len(folders) != len({p.resolve(strict=True) for p in folders}):
        raise ValueError("supply distinct reports")
    def read(file):
        return [json.loads((folder / file).read_bytes()) for folder in folders]
    result = {"images": matching(read("inputs.json"), "linker inputs"), "cases": {}}
    for label, _, _, _ in CASES:
        for workers in (1, 4):
            key = f"{label}-{workers}"
            records = read(key + ".json")
            for record in records:
                validate(record, workers)
            samples = [row for r in records for row in r["samples"]]
            outputs = matching([r["outputs"] for r in records], "ELF outputs")
            cpus = matching([r["cpus"] for r in records], "core assignment")
            stats = result["cases"][key] = dict(cpus=cpus, outputs=outputs, paired={}, absolute={})
            stats["zero_startup_cpu"] = sum(not usable(row, "version", "cpu_ns") for row in samples)
            for metric in ("wall_ns", "cpu_ns", "peak_kib", "minor_faults"):
                stats["absolute"][metric] = {
                    name: {mode: interval([s[mode][name][metric] for s in samples if usable(s, mode, metric)])
                           for mode in MODES}
                    for name in TIMED
                }
                for image, base in PAIRS:
                    pair = stats["paired"].setdefault(f"{image}/{base}", {})
                    pair[metric] = paired(samples, image, base, metric)
                    pair[metric + "_by_trial"] = [paired(r["samples"], image, base, metric) for r in records]
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folders", type=Path, nargs="+")
    args = parser.parse_args()
    print(json.dumps(aggregate(args.folders), indent=2, sort_keys=True))
