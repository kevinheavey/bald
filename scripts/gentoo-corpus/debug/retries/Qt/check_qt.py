"""Check final Qt links and producers without replaying or executing any ELF."""
from collections import Counter
import json
from pathlib import Path
import sys
import tempfile
from types import SimpleNamespace

from retry_qt import TARGETS
import check_capture as gate

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
import replay


def select(records, cpv):
    accepted, excluded = [], []
    for name, record in records:
        reason = gate.classify(record, cpv)
        if not reason and Path(record["output"]).name != TARGETS[cpv]:
            reason = "other output"
        if reason:
            excluded.append(dict(record=name, reason=reason, output=record["output"]))
        else:
            accepted.append((name, record))
    gate.require(len(accepted) == 1, "expected one successful final link")
    return *accepted[0], excluded


def verify(plan, root):
    cpv = plan["recipe"]["cpv"]
    gate.metadata(root, cpv, dict(CFLAGS=gate.DEFAULT, CXXFLAGS=gate.DEFAULT, LDFLAGS=gate.LDFLAGS))
    effective = json.loads(gate.regular(root, "effective.json").read_bytes())
    archives = gate.regular(root, "archives").read_text().split()
    gate.require(archives == effective["A"].split() == [r["file"] for r in plan["recipe"]["archives"]],
                 "compile archive mismatch")
    gate.require(set(effective["USE"].split()) == set(plan["use"].split()), "USE mismatch")
    installed = json.loads(gate.regular(root, "records/installed.json").read_bytes())
    packages = {p["cpv"]: p for p in installed["packages"]}
    for name, dep in plan["providers"].items():
        pkg = packages[name]
        gate.require(pkg["BINPKGMD5"] == dep["BINPKGMD5"] and
                     set(pkg["USE"].split()) == set(dep["USE"].split()), f"wrong provider {name}")
    records = ((p.name, json.loads(gate.regular(root, p.relative_to(root)).read_bytes()))
               for p in sorted((root / "records/links-bfd").glob("*.json")))
    name, record, excluded = select(records, cpv)
    elf = gate.regular(root, "final.elf")
    gate.require(replay.sha256(elf) == record["output_sha256"], "wrong final ELF")
    objects = {}
    with tempfile.TemporaryDirectory() as tmp:
        args = SimpleNamespace(scratch=Path(tmp), store=root / "store")
        direct = gate.inspect_inputs(replay, args, record, {}, objects)
    size, producers = gate.dwarf(elf)
    expected = [p for item in direct for p in objects[item["sha256"]]["producers"]]
    gate.require(Counter(expected) == Counter(producers), "final producer mismatch")
    evidence = dict(cpv=cpv, record=name, excluded=excluded, replay="not run",
                    output=record["output"], sha256=record["output_sha256"],
                    direct_objects=direct, objects=objects, producers=producers, debug_info_bytes=size)
    with (root / "qt-evidence.json").open("x") as f:
        json.dump(evidence, f, indent=2)
    print(cpv, len(direct), "objects,", len(excluded), "excluded,", sorted(set(producers)))


if __name__ == "__main__":
    verify(json.loads(Path(sys.argv[1]).read_bytes()), Path(sys.argv[2]).resolve())
