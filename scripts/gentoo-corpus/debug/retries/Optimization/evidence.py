"""Select exact final links and audit their captured DWARF. No replay."""
import json
from pathlib import Path
import sys
import tempfile
from types import SimpleNamespace

from retry import DEBUG, GMP, PPS
sys.path.insert(0, str(DEBUG.parent))
import check_capture as gate
import replay

TARGETS = {
    GMP: {"libgmpxx.so.4.7.0": 12},
    PPS: dict.fromkeys(("ppsldisc", "ppstest", "ppswatch", "ppsctl"), 1),
}


def select(cpv, records):
    chosen = {}
    for path, record in records:
        name = Path(record["output"]).name
        if name not in TARGETS[cpv] or record["env"].get("EBUILD_PHASE") != "compile":
            continue
        if gate.classify(record, cpv):
            continue
        gate.require(name not in chosen, f"duplicate {name}")
        chosen[name] = (path.name, record)
    gate.require(chosen.keys() == TARGETS[cpv].keys(), f"unexpected final links {list(chosen)}")
    return chosen


def audit(root, row):
    cpv = row["cpv"]
    effective = json.loads(gate.regular(root, "effective.json").read_bytes())
    gate.metadata(root, cpv, {"LDFLAGS": row["ldflags"]})
    archive = Path(row["source"]["file"]).name
    gate.require(gate.regular(root, "archives").read_text().strip() == effective["A"] == archive,
                 "compile archive mismatch")
    gate.require(set(effective["USE"].split()) == set(row["use"].split()), "USE mismatch")
    paths = sorted((root / "records/links-bfd").glob("*.json"))
    chosen = select(cpv, ((p, json.loads(p.read_bytes())) for p in paths))
    objects, links, cache = {}, {}, {}
    with tempfile.TemporaryDirectory() as scratch:
        args = SimpleNamespace(store=root / "store", scratch=Path(scratch))
        for name, (filename, record) in chosen.items():
            direct = gate.inspect_inputs(replay, args, record, cache, objects)
            gate.require(len(direct) == TARGETS[cpv][name], f"unexpected direct count for {name}")
            links[name] = dict(record=filename, sha256=record["output_sha256"], direct=direct)
    for obj in objects.values():
        for producer in obj["producers"]:
            gate.require("-g" in producer.split(), f"missing explicit -g in {producer}")
    return dict(effective=effective, links=links, objects=objects, excluded=len(paths) - len(links),
                dependencies_sha256=row["dependencies_sha256"], replay="not run")


def main(out):
    rows = json.loads((out / "release.json").read_bytes())
    report = {row["cpv"]: audit(out / row["cpv"].split("/")[1], row) for row in rows}
    gate.require(report.keys() == TARGETS.keys(), "incomplete retry")
    (out / "evidence.json").write_text(json.dumps(report, indent=2) + "\n")
    for cpv, item in report.items():
        print(cpv, list(item["links"]), len(item["objects"]), "direct objects, replay not run")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
