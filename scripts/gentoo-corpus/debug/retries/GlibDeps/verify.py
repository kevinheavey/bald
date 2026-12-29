"""Verify raw build evidence without executing a package or replaying links."""
import json
from pathlib import Path
import sys
import tempfile
from types import SimpleNamespace

from stage import HERE, PINS

sys.path[:0] = [str(HERE.parents[1]), str(HERE.parents[2])]
import check_capture as gate
import replay

REQUIRED = {
    "app-admin/analog-6.0.18": {"analog"},
    "app-admin/clsync-0.4.5": {"clsync"},
    "app-admin/gkrellm-2.5.1": {"gkrellmd"},
    "app-text/libwpd-0.10.3": {"libwpd-0.10.so.10.0.3", "wpd2html", "wpd2raw", "wpd2text"},
    "app-text/wv2-0.4.2-r4": {"libwv2.so.4.0.1"},
}


def check_settings(root, cpv):
    job = PINS["packages"][cpv]
    expected = dict(CFLAGS=gate.DEFAULT, CXXFLAGS=gate.DEFAULT, LDFLAGS=gate.LDFLAGS)
    # wv2's src_configure appends its required language standard.
    if cpv == "app-text/wv2-0.4.2-r4":
        del expected["CXXFLAGS"]
    gate.metadata(root, cpv, expected)
    env = json.loads(gate.regular(root, "effective.json").read_bytes())
    if "CXXFLAGS" not in expected:
        gate.require(env["CXXFLAGS"].split() == [*gate.DEFAULT.split(), "-std=c++11"],
                     "unexpected wv2 CXXFLAGS")
    gate.require(sorted(env["USE"].split()) == sorted(job["use"].split()), "USE mismatch")
    archives = gate.regular(root, "archives").read_text().split()
    gate.require(archives == env["A"].split() == [job["archive"]["file"]], "A mismatch")
    installed = json.loads(gate.regular(root, "records/installed.json").read_bytes())
    packages = {p["cpv"]: p for p in installed["packages"]}
    for name in job["dependencies"]:
        gate.require(packages[name]["BINPKGMD5"] == PINS["objects"][name]["md5"],
                     f"wrong installed binary for {name}")
    return env


def verify(root, cpv):
    env = check_settings(root, cpv)
    links, cache, producers, excluded = [], {}, {}, {}
    with tempfile.TemporaryDirectory() as scratch:
        args = SimpleNamespace(store=root / "store", scratch=Path(scratch))
        for path in sorted((root / "records/links-bfd").glob("*.json")):
            record = json.loads(gate.regular(root, path.relative_to(root)).read_bytes())
            reason = gate.classify(record, cpv)
            if cpv == "app-admin/clsync-0.4.5" and record["output"] == "gencompilerflags":
                reason = "build helper generating compilerflags.h without CFLAGS"
            if reason:
                excluded[path.name] = reason
                continue
            objects = gate.inspect_inputs(replay, args, record, cache, producers)
            links.append(dict(record=path.name, output=record["output"],
                              sha256=record["output_sha256"], objects=objects))
    gate.require(links, "no successful package links")
    missing = REQUIRED[cpv] - {Path(link["output"]).name for link in links}
    gate.require(not missing, f"missing package outputs {sorted(missing)}")
    return dict(cpv=cpv, effective=env, links=links, objects=producers, excluded=excluded)


if __name__ == "__main__":
    print(json.dumps(verify(Path(sys.argv[1]).resolve(), sys.argv[2]), indent=2))
