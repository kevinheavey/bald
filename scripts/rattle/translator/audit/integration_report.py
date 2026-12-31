"""Compare matched suite results and record every failure and coverage gap."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re

import exports
import integration as suite
import joined
import link_build as link


def validate_calls(image, row, operations):
    if row["calls"] and (not row["direct"] or image != "trace"):
        raise ValueError("call without an observed diagnostic linker invocation")
    if operations is not None:
        return exports.events(row["calls"], operations)
    return set()


def load(root, reports):
    current = suite.selection(root, "native")
    operations = set(exports.operations(current).values()) if "producer" in current else None
    expected = json.loads((root / "harnesses/inputs.json").read_text())
    order = {}
    for name in suite.SUITES:
        test = root / "harnesses" / name
        if expected[name] != {"source": suite.source_hash(name), "binary": suite.digest(test)}:
            raise ValueError(("harness changed", name))
        order[name] = suite.names(test)
    tables = {}
    inputs = {}
    for folder in reports:
        meta = json.loads((folder / "inputs.json").read_text())
        image = meta["image"]
        if image in tables or image not in (*link.IMAGES, "joined"):
            raise ValueError(("duplicate or unknown image", image))
        build = current
        if image == "joined" and "producer" not in current:
            build = dict(current, joined=joined.verify(root, current))
        if meta["tests"] != expected or meta["build"] != build:
            raise ValueError(("mismatched image or harness", image))
        if any(meta["gnu_ld"] != row["gnu_ld"] for row in inputs.values()):
            raise ValueError("different reference paths across test runs")
        inputs[image] = meta
        tables[image] = {}
        seen = set()
        for name, names in order.items():
            rows = list(map(json.loads, (folder / (name + ".jsonl")).read_text().splitlines()))
            if [row["name"] for row in rows] != names or len(set(names)) != len(names):
                raise ValueError(("missing, duplicate or reordered tests", name))
            for row in rows:
                if (not isinstance(row["exit"], int) or row["direct"] > row["execs"]
                        or row["ok"] != (row["exit"] == 0 and "test result: ok. 1 passed" in row["stdout"])):
                    raise ValueError(("incomplete outcome", name, row["name"]))
                seen.update(validate_calls(image, row, operations))
                tables[image][(name, row["name"])] = row
        if image == "trace" and operations is not None and seen != operations:
            raise ValueError(("unobserved producer operations", sorted(operations - seen)))
    if "native" not in tables or len(tables) < 2:
        raise ValueError("expected original linker and one or more candidate runs")
    return inputs, tables


def counts(rows):
    totals = Counter()
    hits = Counter()
    for row in rows:
        totals["tests"] += 1
        totals["failures"] += int(not row["ok"])
        totals["observed"] += bool(row["direct"])
        totals["observed_pass"] += bool(row["direct"] and row["ok"])
        totals["observed_with_skips"] += bool(row["direct"] and row["skips"])
        totals["unobserved_with_skips"] += bool(not row["direct"] and row["skips"])
        totals["unobserved_without_skips"] += bool(not row["direct"] and not row["skips"])
        totals["encoder"] += any(line.startswith("encode ") for line in row["calls"])
        totals["producer"] += bool(row["calls"])
        totals["producer_pass"] += bool(row["calls"] and row["ok"])
        hits.update({line.split()[0] for line in row["calls"] if re.fullmatch(r"[a-z_]+ [1-9]\d*", line)})
    return dict(totals, exports=dict(hits)) if hits else dict(totals)


def signature(row):
    # Durations, ASLR and PIDs vary. Compare failure sites and named routes,
    # retaining the raw stdout and stderr in the individual suite reports.
    stderr = row["stderr"]
    return {
        "ok": row["ok"], "exit": row["exit"],
        "skips": [re.sub(r"/[^ ]+/tmp[a-z0-9_]+/", "<tmp>/", s) for s in row["skips"]],
        "panic": re.findall(r"panicked at (.+?):\n", stderr),
        "step": re.findall(r"\bstep (\d+):", stderr),
        "routes": re.findall(r"bald: (replace-link|replace-declined|null-link|patch-link):", stderr),
    }


def compare(rows):
    totals = {name: counts(values.values()) for name, values in rows.items()}
    differences = {}
    gaps = {}
    failed = {}
    coverage = {}
    for key, base in rows["native"].items():
        tag = "/".join(key)
        results = {name: data[key] for name, data in rows.items()}
        signals = {name: signature(row) for name, row in results.items()}
        if any(v != signals["native"] for v in signals.values()):
            differences[tag] = signals
        if any(not r["ok"] for r in results.values()):
            failed[tag] = signals
        if not base["direct"] or base["skips"]:
            gaps[tag] = dict(observed=bool(base["direct"]), skips=base["skips"])
        if any(bool(r["direct"]) != bool(base["direct"]) for r in results.values()):
            coverage[tag] = {k: r["direct"] for k, r in results.items()}
    return dict(counts=totals, differences=differences, failures=failed,
                observed_differences=coverage, original_gaps=gaps)


def report(root, folders, output):
    inputs, tables = load(root, folders)
    current = inputs["native"]["build"]
    operations = set(exports.operations(current).values()) if "producer" in current else None
    output.mkdir(parents=True)
    result = compare(tables)
    print("Initial results", json.dumps(result["counts"]), flush=True)
    # Investigate every case without a witnessed invocation on any side.
    # Keep this second execution distinct from the original counts.
    reruns = {image: {} for image in tables}
    for key in tables["native"]:
        if all(table[key]["direct"] for table in tables.values()):
            continue
        name, case = key
        for image in tables:
            test = root / "harnesses" / name
            row = suite.run_one(test, case, root, image)
            validate_calls(image, row, operations)
            reruns[image][key] = row
            with (output / (image + ".jsonl")).open("a") as out:
                print(json.dumps(dict(suite=name, name=case, **row)), file=out)
    recovered = compare(reruns)
    result["rechecks"] = recovered
    result["new_observations"] = ["/".join(k) for k in reruns["native"]
                                  if all(t[k]["direct"] for t in reruns.values())]
    result["recheck_changes"] = {image: ["/".join(k) for k, v in table.items()
                                        if signature(v) != signature(tables[image][k])]
                                 for image, table in reruns.items()}
    result["inputs"] = inputs
    if any(suite.selection(root, image) != entry["build"] for image,entry in inputs.items()):
        raise ValueError("build changed during the rechecks")
    (output / "comparison.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print("Rechecked", len(reruns["native"]), "observed on all", len(result["new_observations"]))
    print("Differing results", len(result["differences"]), "failed tests", len(result["failures"]),
          "recheck differences", len(recovered["differences"]), "changed", sum(map(len, result["recheck_changes"].values())))
    # A shared failure is still a failure. Never publish a green suite for it.
    return bool(result["differences"] or result["failures"] or result["observed_differences"] or recovered["differences"]
                or recovered["failures"] or recovered["observed_differences"] or any(result["recheck_changes"].values()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("images", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("reports", type=Path, nargs="+")
    args = parser.parse_args()
    raise SystemExit(report(args.images.resolve(), args.reports, args.output))
