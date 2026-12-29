"""Verify compile metadata and direct DWARF inputs without executing a link."""
import json
from pathlib import Path
import sys
import tempfile
from types import SimpleNamespace

from retry import GIT, HERE, LOCK, PACKAGES

sys.path[:0] = [str(HERE.parents[1]), str(HERE.parents[2])]
import check_capture as gate
import replay


def verify(cpv, root):
    recipe = PACKAGES[cpv]
    root = root.resolve(strict=True)
    flags = gate.metadata(root, cpv, dict(CFLAGS=gate.DEFAULT, CXXFLAGS=gate.DEFAULT,
                                          LDFLAGS=gate.LDFLAGS))
    effective = json.loads((root / "effective.json").read_bytes())
    archive = Path(recipe["archive"]["file"]).name
    for actual in (effective["A"], gate.regular(root, "archives").read_text()):
        gate.require(actual.split() == [archive], "unexpected A")
    gate.require(set(effective["USE"].split()) == set(recipe["use"].split()), "unexpected USE")
    installed = json.loads((root / "records/installed.json").read_bytes())
    packages = {p["cpv"]: p for p in installed["packages"]}
    for name, digest in LOCK["base"].items():
        gate.require(packages[name]["BINPKGMD5"] == digest, f"wrong base binary for {name}")
    for name in recipe["dependencies"]:
        gate.require(packages[name]["BINPKGMD5"] == LOCK["objects"][name]["md5"],
                     f"wrong installed binary for {name}")
    gate.require("app-eselect/eselect-guile-20250224" in packages, "missing eselect-guile")
    if cpv == GIT:
        gate.require("dev-scheme/bytestructures-2.0.2-r100" in packages, "missing bytestructures")
    objects, links, cache = {}, [], {}
    records = sorted((root / "records/links-bfd").glob("*.json"))
    gate.require(records, "missing GNU link records")
    with tempfile.TemporaryDirectory() as tmp:
        args = SimpleNamespace(store=root / "store", scratch=Path(tmp))
        for file in records:
            record = json.loads(gate.regular(root, file.relative_to(root)).read_bytes())
            if gate.classify(record, cpv):
                continue
            direct = gate.inspect_inputs(replay, args, record, cache, objects)
            links.append(dict(record=file.name, output=record["output"], direct=direct))
    return dict(cpv=cpv, A=archive, flags=flags, links=links, objects=objects,
                status="candidate" if links else "compiled without package links")


if __name__ == "__main__":
    print(json.dumps(verify(sys.argv[1], Path(sys.argv[2])), sort_keys=True))
