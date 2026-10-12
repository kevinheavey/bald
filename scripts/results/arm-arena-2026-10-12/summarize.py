"""Combine the predeclared matrix and target confirmation without pooling."""
import gzip
import json
import sys
from collections import Counter
from pathlib import Path

root = Path(__file__).resolve().parent
sys.path.insert(0, str(next(parent for parent in root.parents if (parent / "bench_stats.py").is_file())))
from bench_stats import holm, one_sided_p, paired_ratio

report = json.load(gzip.open(root / "qualified.json.gz"))
confirmation = json.load(open(root / "confirm64.json"))
assert report["complete"] and not report["failures"]
assert len(report["cells"]) == 24 and report["rounds"] == 24
assert report["interim_alpha"] == {} and report["family"]["comparisons"] == 48
assert confirmation["complete"] and confirmation["rounds"] == 64
assert len(confirmation["cells"]) == 1
cell = confirmation["cells"][0]
assert cell["key"] == "libmergedlo.so-release.fresh.fork"
assert len(set(cell["output_sha256"].values())) == 1
assert confirmation["binaries"]["base"]["sha256"] == report["binaries"]["control"]["sha256"]
assert confirmation["binaries"]["candidate"]["sha256"] == report["binaries"]["bald"]["sha256"]
times = {arm: [s["ms"] for s in cell["samples"] if s["arm"] == arm]
         for arm in ["base", "candidate"]}
assert all(len(values) == 64 for values in times.values())
primary = {
    "ratio_ci": paired_ratio(times["candidate"], times["base"]),
    "p": one_sided_p(times["candidate"], times["base"]),
}
comparisons = [v for c in report["cells"] for v in c["rival_over_bald"].values()]
comparisons.append(primary)
assert len(comparisons) == 49
wins = holm([v["p"]["win"] for v in comparisons], 0.05)
losses = holm([v["p"]["loss"] for v in comparisons], 0.05)
for value, win, loss in zip(comparisons, wins, losses):
    value["joint_family_verdict"] = "win" if win else "loss" if loss else "not established"
counts = {rival: dict(Counter(c["rival_over_bald"][rival]["joint_family_verdict"]
                             for c in report["cells"]))
          for rival in ["control", "mold"]}
assert all(c["verdict"] not in ["win", "loss"] for c in report["aa_control"].values())
assert len(report["stale_output_validation"]) == 18
assert all(v["poisoned_reuse"] == "passed" for v in report["stale_output_validation"].values())
samples = sum(s["round"] >= 0 for c in report["cells"] for s in c["samples"])
assert samples == 1728
validation = sum(len(c["validation"]) for c in report["cells"])
assert validation == 72
summary = {
    "joint_family": {"alpha": 0.05, "comparisons": 49,
                     "wins": sum(wins), "losses": sum(losses),
                     "not_established": 49 - sum(wins) - sum(losses)},
    "matrix_counts": counts, "primary_confirmation": primary,
    "matrix_timed_samples": samples, "confirmation_timed_samples": 128,
    "validation_records": validation,
    "poisoned_reuse": report["stale_output_validation"],
    "aa_control": report["aa_control"], "binaries": report["binaries"],
    "libreoffice_matrix": {c["key"]: c["rival_over_bald"]
                           for c in report["cells"] if "libmergedlo" in c["key"]},
}
(root / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
rows = ["| Case | Control/Bald [95% interval] | Joint verdict | Mold/Bald [95% interval] | Joint verdict |",
        "|---|---:|---|---:|---|"]
for c in report["cells"]:
    row = [c["key"]]
    for rival in ["control", "mold"]:
        value = c["rival_over_bald"][rival]
        ratio, lower, upper = value["ratio_ci"]
        row += [f"{ratio:.6f} [{lower:.6f}, {upper:.6f}]", value["joint_family_verdict"]]
    rows.append("| " + " | ".join(row) + " |")
(root / "cells.md").write_text("\n".join(rows) + "\n")
print(json.dumps({k: summary[k] for k in ["joint_family", "matrix_counts", "primary_confirmation", "libreoffice_matrix"]}, indent=2))
