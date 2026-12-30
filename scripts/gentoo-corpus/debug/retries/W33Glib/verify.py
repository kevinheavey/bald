"""Check a completed private GLib capture without executing its outputs."""

import hashlib
import json
from pathlib import Path
import sys
import tempfile
from types import SimpleNamespace

from w33_glib import DEBUG, JOBS, LOCK
import check_capture as gate

sys.path.insert(0, str(DEBUG.parent))
import replay

GLIB = "dev-libs/glib-2.88.4-r1"
GEE = "dev-libs/libgee-0.20.8"


def settings(root, cpv):
    job = JOBS[cpv]
    gate.metadata(root, cpv, dict(CXXFLAGS=gate.DEFAULT, LDFLAGS=gate.LDFLAGS))
    env = json.loads(gate.regular(root, "effective.json").read_bytes())
    flags = gate.DEFAULT.split()
    if cpv == GEE:
        # vala_setup in the pinned vala.eclass appends this to CFLAGS alone.
        flags.extend(["-g3", "-Wno-incompatible-pointer-types"])
    gate.require(env["CFLAGS"].split() == flags, "unexpected CFLAGS")
    gate.require(env["CHOST"] == "x86_64-pc-linux-gnu", "unexpected CHOST")
    gate.require(sorted(env["USE"].split()) == sorted(job["use"].split()), "unexpected USE")
    name = Path(job["archive"]["file"]).name
    seen = gate.regular(root, "archives").read_text().splitlines()
    gate.require(env["A"].split() == [name] and seen and all(s.split() == [name] for s in seen),
                 "wrong compile A")
    digest = gate.regular(root, "target.sha256").read_text().split()
    gate.require(digest == [job["archive"]["sha256"], name], "wrong target archive hash")
    installed = json.loads(gate.regular(root, "records/installed.json").read_bytes())
    gate.require(installed["input_owners"].get("/usr/lib64/libglib-2.0.so") == GLIB,
                 "wrong GLib owner")
    packages = {p["cpv"]: p for p in installed["packages"]}
    gate.require(len(packages) == len(installed["packages"]), "duplicate installed package")
    for account in job.get("accounts", ()):
        gate.require(account in packages, f"missing {account}")
    for group in ("binaries", "tools"):
        for dep in job[group]:
            pin = LOCK[group][dep]
            row = packages.get(dep)
            gate.require(row and row["USE"].split() == pin["use"].split(), f"missing or wrong USE: {dep}")
            if group == "binaries":
                gate.require(row.get("BINPKGMD5") == pin["md5"] and row["SLOT"] == pin["slot"],
                             f"wrong binary: {dep}")
    return env


def verify(root, cpv):
    env = settings(root, cpv)
    expected = JOBS[cpv]["outputs"]
    links, probes, cache, objects = {}, [], {}, {}
    with tempfile.TemporaryDirectory() as temp:
        args = SimpleNamespace(store=root / "store", scratch=Path(temp))
        for path in sorted((root / "records/links-bfd").glob("*.json")):
            raw = gate.regular(root, path.relative_to(root)).read_bytes()
            record = json.loads(raw)
            reason = gate.classify(record, cpv)
            if reason == "configure probe" and record["env"]["EBUILD_PHASE"] == "configure":
                probes.append(path.name)
                continue
            gate.require(record["env"]["EBUILD_PHASE"] == "compile", "unexpected phase")
            output = record["output"]
            gate.require(reason is None and output in expected and output not in links,
                         f"unexpected link: {output} ({reason})")
            glib = [i["sha256"] for i in record["inputs"] if Path(i["path"]).name == "libglib-2.0.so"]
            gate.require(glib == [LOCK["binaries"][GLIB]["library_sha256"]], "wrong GLib input")
            direct = gate.inspect_inputs(replay, args, record, cache, objects)
            gate.require(len({i["path"] for i in direct}) == len(direct) == expected[output]["objects"],
                         f"wrong object count: {output}")
            links[output] = dict(role=expected[output]["role"], record=path.name,
                                 record_sha256=hashlib.sha256(raw).hexdigest(),
                                 sha256=record["output_sha256"], direct=direct)
    gate.require(links.keys() == expected.keys(), f"missing outputs: {sorted(expected.keys() - links.keys())}")
    for info in objects.values():
        for producer in info["producers"]:
            gate.require("-g" in producer.split(), f"no literal -g: {producer}")
            if cpv == GEE:
                gate.require("-g3" in producer.split(), f"libgee missing -g3: {producer}")
    return dict(cpv=cpv, effective=env, links=links, objects=objects, probes=probes)


if __name__ == "__main__":
    print(json.dumps(verify(Path(sys.argv[1]).resolve(), sys.argv[2]), indent=2))
