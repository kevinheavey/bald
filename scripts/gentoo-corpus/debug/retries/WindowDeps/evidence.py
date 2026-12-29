"""Inspect an offline capture inside the guest without running any linked program."""
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from types import SimpleNamespace

import check_capture as gate
import replay


def verify_archives(actual, recipe):
    expected = sorted(a["file"] for a in recipe["archives"])
    gate.require(expected and sorted(actual.split()) == expected, "archive list mismatch")


def inspect(root, recipes, cpv):
    recipe = recipes[cpv]
    metadata = json.loads((root / "effective.json").read_bytes())
    verify_archives(metadata["A"], recipe)
    verify_archives((root / "archives").read_text(), recipe)
    gate.require(sorted(metadata["USE"].split()) == sorted(recipe["configurations"][0]["use"].split()),
                 "USE mismatch")
    flags = gate.metadata(root, cpv, dict(CFLAGS=gate.DEFAULT, CXXFLAGS=gate.DEFAULT,
                                          LDFLAGS=gate.LDFLAGS))
    links, objects, cache = [], {}, {}
    with TemporaryDirectory() as tmp:
        args = SimpleNamespace(store=root / "store", scratch=Path(tmp))
        for path in sorted((root / "records/links-bfd").glob("*.json")):
            record = json.loads(path.read_bytes())
            reason = gate.classify(record, cpv)
            if reason in ("configure probe", "relocatable"):
                continue
            gate.require(reason is None, reason)
            direct = gate.inspect_inputs(replay, args, record, cache, objects)
            links.append(dict(record=path.name, output=record["output"],
                              sha256=record["output_sha256"], direct=direct))
    gate.require(links, "no qualifying links")
    return dict(cpv=cpv, A=metadata["A"], flags=flags, links=links, objects=objects)


if __name__ == "__main__":
    recipes = json.loads(Path("/seed/recipes.json").read_bytes())
    print(json.dumps(inspect(Path(sys.argv[1]), recipes, sys.argv[2]), indent=2))
