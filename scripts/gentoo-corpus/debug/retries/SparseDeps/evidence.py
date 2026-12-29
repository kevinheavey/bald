"""Run inside the isolated reference system, including all ELF inspection."""
import hashlib
import json
from pathlib import Path
import sys
import tempfile
from types import SimpleNamespace

import check_capture as gate
import replay


def prepare(cpv, target, overlays):
    recipe = Path("/var/db/repos/gentoo") / target["ebuild"]
    gate.require(hashlib.sha256(recipe.read_bytes()).hexdigest() == target["ebuild_sha256"], cpv)
    for name, dep in target["dependencies"].items():
        if name in overlays:
            pf = name.split("/")[1]
            data = Path(f"/seed/bin/{pf}.gpkg.tar").read_bytes()
            gate.require(hashlib.sha256(data).hexdigest() == overlays[name], name)
            gate.require(hashlib.md5(data).hexdigest() == dep["BINPKGMD5"], name)
            print(pf)


def archives(target, effective, captured):
    expected = sorted(target["archives"])
    gate.require(expected and sorted(captured.split()) == expected
                 and sorted(effective["A"].split()) == expected, "archive mismatch")
    gate.require(sorted(effective["USE"].split()) == sorted(target["use"].split()), "USE mismatch")


def flags(cpv, effective):
    cflags = ldflags = ""
    if cpv == "sci-libs/coinor-csdp-6.2.0":
        # The pinned ebuild appends these in src_prepare, including OpenMP.
        cflags = " -DNOSHORTS -DUSEGETTIME -I../include -DUSEOPENMP -fopenmp -DBIT64"
        ldflags = " -fopenmp"
    for key, expected in (("CFLAGS", gate.DEFAULT + cflags), ("CXXFLAGS", gate.DEFAULT),
                          ("LDFLAGS", gate.LDFLAGS + ldflags)):
        gate.require(effective[key].split() == expected.split(), f"unexpected {key}")


def check(root, cpv, target):
    effective = json.loads((root / "effective.json").read_text())
    archives(target, effective, (root / "archives").read_text())
    gate.metadata(root, cpv, {})
    flags(cpv, effective)
    objects, cache, links, excluded = {}, {}, {}, {}
    with tempfile.TemporaryDirectory() as scratch:
        args = SimpleNamespace(scratch=Path(scratch), store=root / "store")
        for path in sorted((root / "records/links-bfd").glob("*.json")):
            record = json.loads(path.read_text())
            reason = gate.classify(record, cpv)
            if (record["output"] == f"/var/tmp/portage/{cpv}/temp/test-tc-openmp"
                    and record["env"].get("EBUILD_PHASE") in ("pretend", "setup")):
                reason = "OpenMP toolchain probe"
            if reason:
                excluded[path.name] = reason
                continue
            links[path.name] = gate.inspect_inputs(replay, args, record, cache, objects)
    gate.require(links and objects, "no direct debug objects")
    report = dict(cpv=cpv, effective=effective, links=links, objects=objects, excluded=excluded)
    (root / "sparse.json").write_text(json.dumps(report, indent=2))
    print(cpv, len(links), "links", len(objects), "distinct direct objects")


if __name__ == "__main__":
    action, cpv = sys.argv[1:]
    plan = json.loads(Path("/seed/plan.json").read_text())
    target = plan["targets"][cpv]
    if action == "prepare":
        prepare(cpv, target, plan["overlays"])
    else:
        check(Path("/corpus"), cpv, target)
