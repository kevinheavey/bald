"""Check raw capture identity and report candidates. DWARF and replay gates follow."""
import json
import os
from pathlib import Path
import sys


def match(plan, record):
    env = record.get("env", {})
    cpv = plan["cpv"]
    category, pf = cpv.split("/")
    if (record.get("exit") != 0 or record.get("flavor") != "bfd"
            or not record.get("output_sha256") or not record.get("output")
            or env.get("CATEGORY", category) != category
            or env.get("PF", pf) != pf):
        return None
    output = os.path.normpath(os.path.join(record["cwd"], record["output"]))
    for target in plan["targets"]:
        path = f"/var/tmp/portage/{cpv}/work/{target['path']}"
        if output == path and env.get("EBUILD_PHASE") == target["phase"]:
            return target
    return None


def report(root):
    def read(name):
        return json.loads((root / name).read_text())

    plan = read("retry.json")
    effective = read("effective.json")
    if (root / "status").read_text().strip() != "0":
        raise ValueError("failed build")
    if set(effective["USE"].split()) != set(plan["release_use"].split()):
        raise ValueError("USE drift")
    if effective["LDFLAGS"] != plan["release_ldflags"]:
        raise ValueError("LDFLAGS drift")
    for key in ("CFLAGS", "CXXFLAGS"):
        flags = effective[key].split()
        if "-g" not in flags or [f for f in flags if f.startswith("-O")] != ["-O0"]:
            raise ValueError(f"unexpected {key}")
    installed = {r["cpv"]: r for r in read("records/installed.json")["packages"]}
    differences = {}
    for dep, expected in plan["dependencies"].items():
        actual = installed.get(dep, {})
        fields = [k for k in expected if expected[k] != actual.get(k)]
        if fields:
            differences[dep] = fields
    found = {}
    for path in sorted((root / "records/links-bfd").glob("*.json")):
        record = json.loads(path.read_text())
        target = match(plan, record)
        if target:
            found.setdefault(target["path"], []).append(path.name)
    missing = [t["path"] for t in plan["targets"] if t["path"] not in found]
    return dict(cpv=plan["cpv"], candidates=found, missing=missing,
                dependency_differences=differences)


if __name__ == "__main__":
    result = report(Path(sys.argv[1]))
    print(json.dumps(result, indent=2))
    sys.exit(bool(result["missing"]))
