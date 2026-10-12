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
clang_report = json.load(open(root / "clang-confirm64.json"))
assert clang_report["complete"] and clang_report["rounds"] == 64
clang_cell = clang_report["cells"][0]
assert clang_cell["key"] == "clang-release.reuse.fork"
assert len(set(clang_cell["output_sha256"].values())) == 1
assert clang_report["binaries"]["base"]["sha256"] == report["binaries"]["control"]["sha256"]
assert clang_report["binaries"]["candidate"]["sha256"] == report["binaries"]["bald"]["sha256"]
clang_times = {arm: [s["ms"] for s in clang_cell["samples"] if s["arm"] == arm]
               for arm in ["base", "candidate"]}
assert all(len(values) == 64 for values in clang_times.values())
clang = {
    "ratio_ci": paired_ratio(clang_times["candidate"], clang_times["base"]),
    "p": one_sided_p(clang_times["candidate"], clang_times["base"]),
    "one_sided_95_lower": paired_ratio(clang_times["candidate"], clang_times["base"], level=0.90)[1],
}
clang["excludes_slowdown_over_one_percent"] = clang["one_sided_95_lower"] > 0.99

final_safety_report = json.load(open(root / "clang-confirm256.json"))
assert final_safety_report["complete"] and final_safety_report["rounds"] == 256
final_cell = final_safety_report["cells"][0]
assert final_cell["key"] == "clang-release.reuse.fork"
assert len(set(final_cell["output_sha256"].values())) == 1
assert final_safety_report["binaries"]["base"]["sha256"] == report["binaries"]["control"]["sha256"]
assert final_safety_report["binaries"]["candidate"]["sha256"] == report["binaries"]["bald"]["sha256"]
final_times = {arm: [s["ms"] for s in final_cell["samples"] if s["arm"] == arm]
               for arm in ["base", "candidate"]}
assert all(len(values) == 256 for values in final_times.values())
final_safety = {
    "ratio_ci": paired_ratio(final_times["candidate"], final_times["base"]),
    "p": one_sided_p(final_times["candidate"], final_times["base"]),
    "one_sided_99_lower": paired_ratio(final_times["candidate"], final_times["base"], level=0.98)[1],
}
final_safety["excludes_slowdown_over_one_percent"] = final_safety["one_sided_99_lower"] > 0.99

comparisons = [v for c in report["cells"] for v in c["rival_over_bald"].values()]
comparisons.extend([primary, clang, final_safety])
assert len(comparisons) == 51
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
    "eligible_to_ship": not any(losses) and primary["joint_family_verdict"] == "win" and final_safety["excludes_slowdown_over_one_percent"],
    "clang_safety_confirmation": clang,
    "final_clang_safety_confirmation": final_safety,
    "joint_family": {"alpha": 0.05, "comparisons": 51,
                     "wins": sum(wins), "losses": sum(losses),
                     "not_established": 51 - sum(wins) - sum(losses)},
    "matrix_counts": counts, "primary_confirmation": primary,
    "matrix_timed_samples": samples, "confirmation_timed_samples": 128, "safety_timed_samples": 128, "final_safety_timed_samples": 512,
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
print(json.dumps({k: summary[k] for k in ["joint_family", "matrix_counts", "primary_confirmation", "clang_safety_confirmation", "final_clang_safety_confirmation", "libreoffice_matrix"]}, indent=2))
