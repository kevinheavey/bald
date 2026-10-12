"""Joint analysis of the fixed matrix, primary confirmation, and safety run."""
import gzip
import json
import sys
from collections import Counter
from pathlib import Path

root = Path(__file__).resolve().parent
sys.path.insert(0, str(next(p for p in root.parents if (p / "bench_stats.py").is_file())))
from bench_stats import holm, one_sided_p, paired_ratio

report = json.load(gzip.open(root / "qualified.json.gz"))
assert report["complete"] and not report["failures"]
assert len(report["cells"]) == 24 and report["rounds"] == 24
assert report["interim_alpha"] == {} and report["family"]["comparisons"] == 48


def confirmation(filename, rounds, key):
    r = json.load(open(root / filename))
    assert r["complete"] and r["rounds"] == rounds and len(r["cells"]) == 1
    c = r["cells"][0]
    assert c["key"] == key and len(set(c["output_sha256"].values())) == 1
    assert r["binaries"]["base"]["sha256"] == report["binaries"]["control"]["sha256"]
    assert r["binaries"]["candidate"]["sha256"] == report["binaries"]["bald"]["sha256"]
    times = {a: [s["ms"] for s in c["samples"] if s["arm"] == a]
             for a in ["base", "candidate"]}
    assert all(len(v) == rounds for v in times.values())
    return {"ratio_ci": paired_ratio(times["candidate"], times["base"]),
            "p": one_sided_p(times["candidate"], times["base"])}, times


primary, _ = confirmation("confirm64.json", 64, "libmergedlo.so-release.fresh.fork")
safety, times = confirmation("clang-confirm512.json", 512, "clang-release.reuse.fork")
safety["one_sided_99_lower"] = paired_ratio(times["candidate"], times["base"], level=.98)[1]
safety["excludes_slowdown_over_half_percent"] = safety["one_sided_99_lower"] > .995
safety["no_established_zero_margin_slowdown"] = safety["ratio_ci"][2] >= 1
values = [v for c in report["cells"] for v in c["rival_over_bald"].values()] + [primary, safety]
wins = holm([v["p"]["win"] for v in values])
losses = holm([v["p"]["loss"] for v in values])
for v, win, loss in zip(values, wins, losses):
    v["joint_family_verdict"] = "win" if win else "loss" if loss else "not_established"
counts = {r: dict(Counter(c["rival_over_bald"][r]["joint_family_verdict"] for c in report["cells"]))
          for r in ["control", "mold"]}
assert all(c["verdict"] not in ["win", "loss"] for c in report["aa_control"].values())
assert len(report["stale_output_validation"]) == 18
assert all(v["poisoned_reuse"] == "passed" for v in report["stale_output_validation"].values())
samples = sum(s["round"] >= 0 for c in report["cells"] for s in c["samples"])
assert samples == 1728
validation = sum(len(c["validation"]) for c in report["cells"])
assert validation == 72
summary = {
    "eligible_to_ship": not any(losses) and primary["joint_family_verdict"] == "win" and (safety["excludes_slowdown_over_half_percent"] and safety["no_established_zero_margin_slowdown"]),
    "joint_family": {"alpha": .05, "comparisons": len(values), "wins": sum(wins),
                     "losses": sum(losses), "not_established": len(values) - sum(wins) - sum(losses)},
    "matrix_counts": counts, "primary_confirmation": primary, "clang_safety": safety,
    "matrix_timed_samples": samples, "primary_timed_samples": 128, "safety_timed_samples": 1024,
    "validation_records": validation, "poisoned_reuse": report["stale_output_validation"],
    "aa_control": report["aa_control"], "binaries": report["binaries"],
    "libreoffice_matrix": {c["key"]: c["rival_over_bald"] for c in report["cells"] if "libmergedlo" in c["key"]},
}
(root / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
rows = ["| Case | Control/Bald [95% interval] | Joint verdict | Mold/Bald [95% interval] | Joint verdict |",
        "|---|---:|---|---:|---|"]
for c in report["cells"]:
    row = [c["key"]]
    for r in ["control", "mold"]:
        v = c["rival_over_bald"][r]
        ratio, lo, hi = v["ratio_ci"]
        row += [f"{ratio:.6f} [{lo:.6f}, {hi:.6f}]", v["joint_family_verdict"]]
    rows.append("| " + " | ".join(row) + " |")
(root / "cells.md").write_text("\n".join(rows) + "\n")
print(json.dumps({k: summary[k] for k in ["eligible_to_ship", "joint_family", "matrix_counts", "primary_confirmation", "clang_safety"]}, indent=2))
