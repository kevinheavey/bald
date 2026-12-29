"""Check the completed ebuild, installed variants and all package inputs of shipped links."""
import hashlib
import json
from pathlib import Path
import re
import runpy
import sys
import tempfile
from types import SimpleNamespace

from stage import HERE, PLAN, PROTO, check

sys.path[:0] = [str(HERE.parent.parent), str(HERE.parent.parent.parent)]
import check_capture as gate
import replay

CAPTURE_SCRIPT = Path(replay.__file__).with_name("ld-capture.py")
thin_archive_members = runpy.run_path(str(CAPTURE_SCRIPT))["thin_archive_members"]
FIELDS = ("USE", "BINPKGMD5", "SLOT", "BUILD_TIME")
# Sorted dependency snapshots restricted to the 304 VDB entries in the pilot base.
BASE_VDB = "0d27042d864da859c3bc634c3a8056aec34eb00fd005b7fba0b55f4af69ca57c"


def dependencies(packages, job):
    installed = {p["cpv"]: p for p in packages}
    gate.require(len(installed) == len(packages), "duplicate VDB record")
    for name, expected in job["binaries"].items():
        actual = installed.pop(name, {})
        gate.require(all(actual.get(k) == expected[k] for k in FIELDS), f"wrong GPKG {name}")
    gate.require(installed.pop(PROTO, {}).get("USE") == job["protocol_use"], "wrong X11 headers")
    base = {name: {k: p.get(k) for k in FIELDS} for name, p in installed.items()}
    digest = hashlib.sha256(json.dumps(base, sort_keys=True).encode()).hexdigest()
    gate.require(len(base) == 304 and digest == BASE_VDB, "unexpected base VDB")


def settings(root, cpv, job):
    flags = gate.DEFAULT
    gate.metadata(root, cpv, dict(CFLAGS=flags, CXXFLAGS=flags, LDFLAGS=job["ldflags"]))
    env = json.loads(gate.regular(root, "effective.json").read_bytes())
    archive = Path(job["source"]["file"]).name
    saved = gate.regular(root, "archives").read_text().splitlines()
    gate.require(saved and all(line.split() == [archive] for line in saved)
                 and env["A"].split() == [archive], "wrong compile-phase A")
    digest = gate.regular(root, "archive.sha256").read_text().strip()
    gate.require(digest == job["source"]["sha256"], "wrong guest archive hash")
    gate.require(sorted(env["USE"].split()) == sorted(job["config"]["use"].split()), "wrong USE")
    gate.require(env["CHOST"] == "x86_64-pc-linux-gnu", "wrong CHOST")
    installed = json.loads(gate.regular(root, "records/installed.json").read_bytes())
    dependencies(installed["packages"], job)
    return env, installed["input_owners"]


def members(record, expected, scratch, cache, objects):
    """inspect_inputs has unpacked and authenticated every file including thin members."""
    if not expected:
        return []
    inputs = {i["path"]: i["sha256"] for i in record["inputs"]}
    archive = scratch / inputs["libwavbreaker.a"]
    names = [str(Path(p).relative_to(scratch)) for p in thin_archive_members(str(archive))]
    gate.require(names == expected, "wrong thin archive membership")
    found = []
    for name in names:
        digest = inputs.get(record["cwd"] + "/" + name)
        gate.require(digest in cache, f"missing thin member {name}")
        header = cache[digest][1]
        gate.require(header.startswith(b"\x7fELF\x02\x01") and header[16:20] == b"\x01\0>\0",
                     f"invalid thin object {name}")
        if digest not in objects:
            length, values = gate.dwarf(scratch / digest)
            objects[digest] = dict(debug_info_bytes=length, producers=values)
        found.append(dict(path=name, sha256=digest))
    return found


def providers(record, owners, expected):
    pairs = {(i["sha256"], owners[i[k]]) for i in record["inputs"] for k in ("path", "real")
             if i.get(k) in owners}
    gate.require(expected.items() <= pairs, "missing release provider or changed input")


def verify(root, cpv, job):
    env, owners = settings(root, cpv, job)
    links, objects, cache, excluded = {}, {}, {}, {}
    directory = root / "records/links-bfd"
    with tempfile.TemporaryDirectory() as tmp:
        args = SimpleNamespace(store=root / "store", scratch=Path(tmp))
        for path in sorted(directory.glob("*.json")):
            raw = gate.regular(root, path.relative_to(root)).read_bytes()
            record = json.loads(raw)
            reason = gate.classify(record, cpv)
            if reason == "configure probe":
                excluded[path.name] = reason
                continue
            gate.require(reason is None, f"unexpected {reason}")
            name = record["output"]
            gate.require(record["env"]["EBUILD_PHASE"] == "compile", "unexpected phase")
            gate.require(name in job["outputs"] and name not in links, f"unexpected link {name}")
            expected = job["outputs"][name]
            direct = gate.inspect_inputs(replay, args, record, cache, objects)
            archives = [i for i in record["inputs"] if i["path"] == "libwavbreaker.a"]
            gate.require(sorted(i["path"] for i in direct + archives) == expected["operands"],
                         f"{name}: package operands differ from release")
            providers(record, owners, expected["providers"])
            thin = members(record, expected["members"], args.scratch, cache, objects)
            links[name] = dict(record=path.name, capture_sha256=hashlib.sha256(raw).hexdigest(),
                               sha256=record["output_sha256"], size=record["output_size"],
                               providers=len(expected["providers"]), direct=direct, members=thin)
    gate.require(links and links.keys() == job["outputs"].keys(), "missing shipped link")
    for info in objects.values():
        for producer in info["producers"]:
            flags = [f for f in producer.split() if re.fullmatch(r"-g(?:gdb)?[0-3]?", f)]
            gate.require(flags and flags[-1] == "-g", f"missing final -g in {producer}")
    return dict(cpv=cpv, effective=env, archive_sha256=job["source"]["sha256"],
                links=links, objects=objects, excluded=excluded)


if __name__ == "__main__":
    plan, capture = map(Path, sys.argv[1:])
    jobs = json.loads(check(plan, PLAN).read_bytes())["jobs"]
    cpv = capture.name.replace("__", "/")
    print(json.dumps(verify(capture.resolve(strict=True), cpv, jobs[cpv]), indent=2, sort_keys=True))
