"""Isolate startup and compare real links with and without the producer."""
import argparse
import itertools
import json
import os
from pathlib import Path
from random import Random
import tempfile

import joined
import link_workload as link
from link_report import interval
from measure import monitor, sample
from processes import subreaper


MODES = ("version", "plain", "packed")
PLAIN = ("-z", "nopack-relative-relocs")


def schedule(cases=MODES):
    # Each implementation appears equally often in every position.
    # Keep the same image order for the paired on/off comparison.
    orders = list(itertools.permutations(link.TIMED)) * 2
    permutations = list(itertools.permutations(cases))
    if not cases or len(cases) != len(set(cases)) or len(orders) % len(permutations):
        raise ValueError("unbalanced cases")
    modes = permutations * (len(orders) // len(permutations))
    rng = Random(7041)
    rng.shuffle(orders)
    rng.shuffle(modes)
    return list(zip(orders, modes, strict=True))


def interleaved(workers, cases, observe):
    original = os.sched_getaffinity(0)
    cpus = link.cpus_for(workers)
    rows = []
    order = schedule(cases)
    os.sched_setaffinity(0, cpus)
    try:
        for images, modes in [(tuple(link.TIMED), cases), *order]:
            record = {}
            for mode in modes:
                group = record[mode] = {}
                for image in images:
                    group[image] = observe(mode, image)
            rows.append(record)
    finally:
        os.sched_setaffinity(0, original)
    return {"cpus": cpus, "order": order, "samples": rows[1:]}


def measure(root, tool, work, outputs, workers, banner):
    env = link.environment(work)

    def observe(mode, image):
        link.clean(work)
        if mode == "version":
            command = [root / image / "bald", "-flavor", "ld.lld", "--version"]
        else:
            command = link.command(root, image, workers, options=PLAIN if mode == "plain" else ())
        out, stats = sample(tool, command, cwd=work, env=env)
        if out.returncode or out.stderr or out.stdout != (banner if mode == "version" else b""):
            raise ValueError((image, mode, out))
        if mode != "version" and link.execute(work) != outputs[mode]["sha256"]:
            raise ValueError(("output changed", image, mode))
        return stats

    return interleaved(workers, MODES, observe)


def differences(rows):
    result = {}
    for image in link.TIMED:
        metrics = result[image] = {}
        for key in ("cpu_ns", "wall_ns"):
            extra = {}
            for mode in MODES:
                extra[mode] = [row[mode][image][key] - row[mode]["native"][key] for row in rows]
            extra["packed_minus_plain"] = [a - b for a, b in zip(extra["packed"], extra["plain"], strict=True)]
            metrics[key] = {mode: interval(obs) for mode, obs in extra.items()}
            metrics[key]["absolute"] = {mode: interval([row[mode][image][key] for row in rows]) for mode in MODES}
    return result


def run(root, output):
    def inputs():
        manifest = link.verify(root)
        return dict(manifest, joined=joined.verify(root, manifest))

    manifest = inputs()
    version = (manifest["version"] + "\n").encode()
    output.mkdir(mode=0o700)
    (output / "inputs.json").write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n")
    for label, members, size, gap in link.CASES:
        with tempfile.TemporaryDirectory(dir=root) as temp, subreaper():
            work = Path(temp) / label
            tool = monitor(Path(temp))
            count = link.compile_fixture(work, members, size, gap)
            outputs = {
                "plain": link.compare(work, root, count, options=PLAIN, packed=False),
                "packed": link.compare(work, root, count),
            }
            if outputs["plain"]["sha256"] == outputs["packed"]["sha256"]:
                raise ValueError("packing did not change the ELF")
            for workers in (1, 4):
                data = measure(root, tool, work, outputs, workers, version)
                summary = differences(data["samples"])
                path = output / f"{label}-{workers}.json"
                path.write_text(json.dumps(dict(data, outputs=outputs, differences=summary), indent=2) + "\n")
                for name in link.TIMED[1:]:
                    delta = summary[name]["wall_ns"]
                    print(label, workers, name, "wall microseconds over native",
                          {k: round(d["median"] / 1000) for k, d in delta.items() if k != "absolute"}, flush=True)
    if inputs() != manifest:
        raise ValueError("inputs changed during measurements")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("images", type=Path)
    parser.add_argument("report", type=Path)
    args = parser.parse_args()
    run(args.images.resolve(), args.report.resolve())
