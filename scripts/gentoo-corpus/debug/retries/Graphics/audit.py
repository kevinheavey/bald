"""Compare raw capture settings and installed inventory with release evidence."""

import json
from pathlib import Path
import sys


PINS = json.loads(Path(__file__).with_name("targets.json").read_text())


def audit(job):
    plan = json.loads((job / "plan.json").read_text())
    row = plan["release"]
    raw = job / "raw"
    actual = json.loads((raw / "effective.json").read_text())
    installed = json.loads((raw / "records/installed.json").read_text())
    if installed["target"] != row["cpv"] or (raw / "status").read_text().strip() != "0":
        raise ValueError("failed or mismatched capture")
    packages = {p["cpv"]: p for p in installed["packages"]}
    changes = {}
    for cpv, before in row["dependencies"].items():
        if cpv == row["cpv"]:
            continue
        after = packages.get(cpv, {})
        diff = {k: [v, after.get(k)] for k, v in before.items() if after.get(k) != v}
        if diff:
            changes[cpv] = diff
    links = list((raw / "records/links-bfd").glob("*.json"))
    outputs = {}
    for path in links:
        record = json.loads(path.read_text())
        if (record["exit"] == 0 and record["flavor"] == "bfd"
                and Path(record["output"] or "").name == PINS[row["cpv"]]["output"]
                and record.get("output_sha256")):
            outputs[path.name] = record["output_sha256"]
    delta = {
        "effective": actual,
        "release": {k: row[k] for k in ("cpv", "build_ok", "cflags", "cxxflags", "ldflags", "use")},
        "inventory_changes": changes,
        "additional": sorted(packages.keys() - row["dependencies"].keys()),
        "raw_links": len(links),
        "target_outputs": outputs,
    }
    (job / "differences.json").write_text(json.dumps(delta, indent=2, sort_keys=True) + "\n")
    if not outputs or set(actual["USE"].split()) != set(row["use"].split()):
        raise ValueError("missing target link or changed target USE")
    for key in ("CFLAGS", "CXXFLAGS"):
        flags = actual[key].split()
        if (not set(plan["requested_flags"].split()).issubset(flags)
                or "-g0" in flags or [f for f in flags if f.startswith("-O")] != ["-O0"]):
            raise ValueError(key)
    for dep in plan["additional_inventory"]:
        if dep not in packages or set(packages[dep]["USE"].split()) != set(
                row["dependencies"][dep]["USE"].split()):
            raise ValueError(f"dependency drift: {dep}")


if __name__ == "__main__":
    audit(Path(sys.argv[1]))
