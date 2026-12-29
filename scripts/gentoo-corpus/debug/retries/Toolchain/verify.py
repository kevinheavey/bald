"""Screen selected compile-phase links in the guest. No replay."""
import json
from pathlib import Path
import sys
import tempfile
from types import SimpleNamespace

import check_capture as gate
import replay

OUTPUTS = {
    "dev-embedded/picp-0.6.8": {"picp", "picsnoop", "fixchksum"},
    "dev-lang/whitespace-0.4": {"wspace"},
    "dev-libs/libiconv-1.17": {"libiconv.so.2.6.1", "libcharset.so.1.0.0", "iconv_no_i18n"},
    "dev-libs/libzia-4.75": {"libzia-4.75.so"},
    "dev-util/maxcso-1.13.0": {"maxcso"},
}


def candidate(record, cpv):
    return Path(record["output"]).name in OUTPUTS[cpv] and gate.classify(record, cpv) is None


def verify(root, cpv, scratch):
    recipe = json.loads(Path(__file__).with_name("inputs.json").read_text())[cpv]
    flags = gate.DEFAULT
    if cpv in ("dev-util/maxcso-1.13.0", "dev-libs/libzia-4.75"):
        flags += " -g3 -fno-eliminate-unused-debug-symbols -fno-eliminate-unused-debug-types"
    gate.metadata(root, cpv, dict(CFLAGS=flags, CXXFLAGS=flags, LDFLAGS=gate.LDFLAGS))
    effective = json.loads((root / "effective.json").read_text())
    gate.require(effective["A"] == (root / "archives").read_text().strip()
                 == Path(recipe["archive"]["file"]).name, "wrong compile archives")
    gate.require(set(effective["USE"].split()) == set(recipe["use"].split()), "wrong USE")
    installed = json.loads((root / "records/installed.json").read_text())
    packages = {p["cpv"]: p for p in installed["packages"]}
    for name, dep in recipe["deps"].items():
        gate.require(packages[name]["BINPKGMD5"] == dep["md5"], f"wrong binary for {name}")
    args = SimpleNamespace(store=root / "store", scratch=scratch)
    cache, objects, links = {}, {}, {}
    excluded = 0
    for path in sorted((root / "records/links-bfd").glob("*.json")):
        record = json.loads(path.read_text())
        if not candidate(record, cpv):
            excluded += 1
            continue
        name = Path(record["output"]).name
        gate.require(name not in links, "ambiguous final link")
        try:
            direct = gate.inspect_inputs(replay, args, record, cache, objects)
        except ValueError as error:
            raise ValueError(f"{name} ({path.name}): {error}") from error
        links[name] = dict(record=path.name, output_sha256=record["output_sha256"], direct=direct)
    gate.require(links.keys() == OUTPUTS[cpv], f"missing targets: {OUTPUTS[cpv] - links.keys()}")
    return dict(cpv=cpv, replay="not run", excluded=excluded, links=links, objects=objects)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        print(json.dumps(verify(Path("/corpus"), sys.argv[1], Path(work)), indent=2))
