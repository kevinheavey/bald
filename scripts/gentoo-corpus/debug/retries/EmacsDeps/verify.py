"""Screen raw GNU captures using the corpus metadata, store and DWARF checks."""
import json
from pathlib import Path
import sys
import tempfile
from types import SimpleNamespace

from stage import LOCK

DEBUG = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(DEBUG), str(DEBUG.parent)]
import replay
from check_capture import DEFAULT, LDFLAGS, classify, inspect_inputs, metadata, regular, require

OUTPUTS = {
    "doxymacs": {"doxymacs_parser"},
    "emms": {"emms-print-metadata"},
    "gnuserv": {"gnuserv", "gnuclient"},
    "vm": {"base64-decode", "base64-encode", "qp-decode", "qp-encode"},
    "vterm": {"vterm-module.so"},
}


def settings(cpv, effective, archives, packages):
    target = LOCK["targets"][cpv]
    require(sorted(effective["A"].split()) == sorted(archives.split()) == sorted(target["archives"]),
            "compile archive mismatch")
    require(set(effective["USE"].split()) == set(target["use"].split()), "target USE mismatch")
    for name, dep in (LOCK["common"] | target["extras"]).items():
        actual = packages[name]
        require(actual["SLOT"] == dep["SLOT"] and set(actual["USE"].split()) == set(dep["USE"].split()),
                f"wrong slot or USE for {name}")
        if name in LOCK["binary"]:
            require(actual["BINPKGMD5"] == dep["BINPKGMD5"], f"wrong binary for {name}")


def verify(cpv, root):
    root = root.resolve(strict=True)
    metadata(root, cpv, dict(CFLAGS=DEFAULT, CXXFLAGS=DEFAULT, LDFLAGS=LDFLAGS))
    effective = json.loads(regular(root, "effective.json").read_bytes())
    installed = json.loads(regular(root, "records/installed.json").read_bytes())
    settings(cpv, effective, regular(root, "archives").read_text(),
             {p["cpv"]: p for p in installed["packages"]})
    expected = OUTPUTS[cpv.split("/")[1].split("-")[0]]
    found, producers, cache = {}, {}, {}
    with tempfile.TemporaryDirectory() as tmp:
        args = SimpleNamespace(store=root / "store", scratch=Path(tmp))
        for path in sorted((root / "records/links-bfd").glob("*.json")):
            record = json.loads(regular(root, path.relative_to(root)).read_bytes())
            name = Path(record["output"]).name
            if name not in expected or classify(record, cpv):
                continue
            require(name not in found, f"duplicate output {name}")
            objects = inspect_inputs(replay, args, record, cache, producers)
            found[name] = dict(record=path.name, sha256=record["output_sha256"], objects=objects)
    require(found.keys() == expected, f"missing links: {expected - found.keys()}")
    return dict(cpv=cpv, archives=effective["A"], links=found, objects=producers)


if __name__ == "__main__":
    print(json.dumps(verify(sys.argv[1], Path(sys.argv[2])), sort_keys=True))
