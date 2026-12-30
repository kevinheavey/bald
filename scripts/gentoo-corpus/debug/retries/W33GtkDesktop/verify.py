"""Check a completed W33 capture and the actual DWARF of every direct object."""
import argparse
import json
from pathlib import Path
import re
import sys
import tempfile
from types import SimpleNamespace

from recipe import LOCK, TARGETS, binaries, support

DEBUG = Path(__file__).resolve().parent.parent.parent
sys.path.extend([str(DEBUG), str(DEBUG.parent)])
import check_capture as gate
from check_capture import require
import replay


def settings(root, cpv):
    job = TARGETS[cpv]
    # The generic gate's compiler allowlist excludes Gigolo's ebuild macro.
    # Check both complete flag sequences against the release-derived lock.
    gate.metadata(root, cpv, dict(LDFLAGS=gate.LDFLAGS))
    env = json.loads(gate.regular(root, "effective.json").read_bytes())
    for key in ("CFLAGS", "CXXFLAGS"):
        require(env[key].split() == job["flags"].split(), f"unexpected {key}")
    require(env["CHOST"] == "x86_64-pc-linux-gnu" and not env["RESTRICT"], "unexpected profile")
    require(sorted(env["USE"].split()) == sorted(job["use"].split()), "unexpected USE")
    archive = Path(job["archive"]).name
    observed = gate.regular(root, "archives").read_text().splitlines()
    require(observed and env["A"].split() == [archive]
            and all(line.split() == [archive] for line in observed), "unexpected compile A")
    require(gate.regular(root, "archive.sha256").read_text() == f"{job['sha256']}  {archive}\n",
            "wrong source archive hash")
    installed = json.loads(gate.regular(root, "records/installed.json").read_bytes())
    packages = {p["cpv"]: p for p in installed["packages"]}
    require(len(packages) == len(installed["packages"]), "ambiguous installed CPV")
    for name, spec in binaries(cpv).items():
        pkg = packages.get(name, {})
        require(pkg.get("BINPKGMD5") == spec["md5"] and pkg.get("USE") == spec["use"]
                and pkg.get("BUILD_TIME") == spec["build_time"] and pkg.get("SLOT") == spec["slot"],
                f"wrong binary or USE for {name}")
    for name in support(cpv):
        require(packages.get(name, {}).get("USE") == LOCK["built"][name],
                f"missing or mismatched source dependency {name}")
    return env


def verify(root, cpv):
    root = root.resolve(strict=True)
    effective = settings(root, cpv)
    job = TARGETS[cpv]
    links = root / "records/links-bfd"
    require(links.resolve(strict=True) == links and links.is_dir(), "unsafe records directory")
    excluded, objects, selected = {}, {}, None
    for path in sorted(links.glob("*.json")):
        record = json.loads(gate.regular(links, path.name).read_bytes())
        reason = gate.classify(record, cpv)
        if reason:
            excluded[path.name] = reason
            continue
        require(selected is None and record["output"] == job["output"]
                and record["env"].get("EBUILD_PHASE") == "compile", "unexpected package link")
        with tempfile.TemporaryDirectory() as tmp:
            args = SimpleNamespace(store=root / "store", scratch=Path(tmp))
            direct = gate.inspect_inputs(replay, args, record, {}, objects)
        require(sorted(obj["path"] for obj in direct) == job["objects"], "wrong direct objects")
        # gate.dwarf already checks each CU for final -O0 and enabled debug.
        for obj in objects.values():
            for producer in obj["producers"]:
                debug = [x for x in producer.split() if re.fullmatch(r"-g(?:gdb)?[0-3]?", x)]
                require(debug[-1] == "-g", f"expected final -g: {producer}")
        selected = dict(record=path.name, output=record["output"], sha256=record["output_sha256"],
                        size=record["output_size"], kind=record["output_kind"], direct=direct)
    require(selected, "missing final package link")
    return dict(cpv=cpv, effective=effective, source_sha256=job["sha256"],
                link=selected, objects=objects, excluded=excluded)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("capture", type=Path)
    parser.add_argument("cpv", choices=TARGETS)
    args = parser.parse_args()
    print(json.dumps(verify(args.capture, args.cpv), indent=2, sort_keys=True))
