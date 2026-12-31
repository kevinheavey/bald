"""Quantify fixed overhead, link size and repeated in-process calls in matched runs."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from statistics import median

from latency_report import paired, population, usable, validate_samples
from link_report import PAIRS, matching
from link_workload import TIMED
from owner_latency import FLAVORS, MODES, SIZES
from owner_report import hits, operations

CONTRASTS = (("small", "version"), ("large", "version"), ("large", "small"))
METRICS = ("wall_ns", "cpu_ns", "minor_faults", "major_faults", "peak_kib")
ROUNDS = {"short": 3_000_000, "block": 1_000_000, "long": 24_000, "order": 1_000_000}


def calls(reports, manifest):
    control = {k: v for k, v in manifest.items() if k != "operations"}
    if any(r["inputs"] != control or set(r["measurements"]) != set(ROUNDS) for r in reports):
        raise ValueError("different consumer or call cases")
    result = {}
    for case, rounds in ROUNDS.items():
        records = [r["measurements"][case] for r in reports]
        images = matching([r["binary_sha256"] for r in records], "clients")
        if (set(images) != set(TIMED) or images["rust"] != images["rattle"]
                or len(set(images.values())) != 3):
            raise ValueError("different caller, missing control or missing joined image")
        answer = matching([r["stdout_sha256"] for r in records], "call outputs")
        values = {name: [] for name in TIMED}
        for r in records:
            times = r["cpu_wall_ns"]
            if r["args"] != [case] or set(times) != set(TIMED) or len(r["cpus"]) != 1:
                raise ValueError("wrong client measurement")
            for name, samples in times.items():
                if (len(samples) != 16 or any(len(t) != 2 or any(type(x) is not int or x <= 0 for x in t)
                                              for t in samples)):
                    raise ValueError("missing client observations")
                ratios = [round(median(t[i] / native[i] for t, native in
                                       zip(samples, times["native"], strict=True)), 4) for i in range(2)]
                if ratios != r["paired_cpu_wall_ratio"][name]:
                    raise ValueError("inconsistent call ratios")
                values[name].extend(samples)
        stats = result[case] = dict(binary_sha256=images, stdout_sha256=answer, rounds=rounds)
        for i, metric in enumerate(("cpu_ns", "wall_ns")):
            absolute = {n: population([v[i] / rounds for v in obs]) for n, obs in values.items()}
            ratios = {}
            delta = {}
            for image, base in PAIRS:
                key = f"{image}/{base}"
                pairs = list(zip(values[image], values[base], strict=True))
                ratios[key] = population([a[i] / b[i] for a, b in pairs])
                delta[key] = population([(a[i] - b[i]) / rounds for a, b in pairs])
            stats[metric] = dict(per_iteration=absolute, ratio=ratios, extra_per_iteration=delta)
    return result


def links(records, workers, expected):
    for record in records:
        validate_samples(record, workers, MODES)
    outputs = matching([r["outputs"] for r in records], "matched DSO controls")
    banner = matching([r["banner"] for r in records], "startup controls")
    if (not banner or set(outputs) != set(SIZES)
            or any(len({o[k] for o in outputs.values()}) != len(SIZES) for k in ("sha256", "object_sha256"))):
        raise ValueError("missing banner or identical ELF inputs or outputs")
    for mode, size in SIZES.items():
        case = outputs[mode]
        if case["symbols"] != size or not {"elf_hash", "default_order", "array_type"} <= hits(case, expected):
            raise ValueError("wrong library or missing live operations")
    rows = [row for r in records for row in r["samples"]]
    comparisons = {f"{a}/{b}": {k: paired(rows, a, b, k, MODES, CONTRASTS) for k in METRICS}
                   for a, b in PAIRS}
    absolute = {name: {mode: {k: population([r[mode][name][k] for r in rows if usable(r, mode, k)])
                               for k in METRICS} for mode in MODES} for name in TIMED}
    missing = sum(not usable(r, "version", "cpu_ns") for r in rows)
    return dict(outputs=outputs, banner=banner, pairs=len(rows), zero_startup_cpu=missing,
                absolute=absolute, paired=comparisons)


def aggregate(paths):
    if len(paths) < 2 or len(set(p.resolve(strict=True) for p in paths)) != len(paths):
        raise ValueError("provide at least two distinct trials")

    def read(name):
        return [json.loads((p / (name + ".json")).read_bytes()) for p in paths]

    data = matching([(p / "inputs.json").read_bytes() for p in paths], "consumer manifest")
    manifest = json.loads(data)
    expected = operations(manifest)
    result = dict(manifest_sha256=sha256(data).hexdigest(), calls=calls(read("calls"), manifest), links={})
    for flavor in FLAVORS:
        for workers in (1, 4):
            name = f"{flavor}-{workers}"
            result["links"][name] = links(read(name), workers, expected)
        matching([result["links"][f"{flavor}-{w}"]["outputs"] for w in (1, 4)], "thread-count controls")
    for mode in SIZES:
        matching([case["outputs"][mode]["object_sha256"] for case in result["links"].values()], mode)
    return result


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("folders", type=Path, nargs="+")
    print(json.dumps(aggregate(cli.parse_args().folders), indent=2, sort_keys=True))
