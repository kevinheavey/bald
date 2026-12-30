"""Inspect the compile capture, including NEdit's static libraries. Never run a target."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
if not (HERE / "check_capture.py").exists():
    sys.path[:0] = [str(HERE.parents[1]), str(HERE.parents[2])]
import check_capture as gate
import replay

LOCK = json.loads((HERE / "inputs.json").read_bytes())
REQUIRED = {
    "app-editors/nedit-5.8": {"nedit", "nc"},
    "media-libs/imlib-1.9.15-r9": {"libImlib.so.1.9.15"},
    "media-sound/tk707-0.8-r2": {"tk707bin", "tk707tcl"},
    "x11-libs/fox-1.7.85": {"libFOX-1.7.so.0.0.85", "libCHART-1.7.so.0.0.85",
                           "ControlPanel", "reswrap"},
    "x11-misc/kbdd-0.7.1": {"kbdd"},
}


def settings(root, cpv, baseline=False):
    job = LOCK["packages"][cpv]
    gate.metadata(root, cpv, {"LDFLAGS": gate.LDFLAGS})
    env = json.loads(gate.regular(root, "effective.json").read_bytes())
    names = gate.regular(root, "archives").read_text().split()
    expected = sorted(Path(path).name for path in job["archives"])
    gate.require(names == env["A"].split() and sorted(names) == expected, "wrong compile A")
    gate.require(env["CHOST"] == "x86_64-pc-linux-gnu", "wrong CHOST")
    gate.require(sorted(env["USE"].split()) == sorted(job["use"].split()), "wrong USE")
    c = cxx = gate.DEFAULT
    if not baseline and cpv in ("media-sound/tk707-0.8-r2", "x11-misc/kbdd-0.7.1"):
        c += " -std=gnu17"
    if not baseline and cpv == "media-libs/imlib-1.9.15-r9":
        c += " -g3"
    if cpv == "x11-libs/fox-1.7.85":
        c = cxx = gate.DEFAULT + " -fno-strict-aliasing"
    for key, expected in (("CFLAGS", c), ("CXXFLAGS", cxx)):
        gate.require(env[key].split() == expected.split(), f"unexpected {key}: {env[key]}")
    installed = json.loads(gate.regular(root, "records/installed.json").read_bytes())
    packages = {p["cpv"]: p for p in installed["packages"]}
    gate.require(len(packages) == len(installed["packages"]), "duplicate installed package")
    gate.require(cpv not in packages, "target already installed")
    proto = packages.get("x11-base/xorg-proto-2025.1", {})
    gate.require(sorted(proto.get("USE", "").split()) == ["abi_x86_64", "amd64", "elibc_glibc", "kernel_linux"],
                 "wrong protocol headers")
    for name in job["dependencies"]:
        dep = LOCK["binaries"][name]
        gate.require(name in packages and packages[name].get("BINPKGMD5") == dep["md5"]
                     and sorted(packages[name]["USE"].split()) == sorted(dep["use"].split()),
                     f"wrong installed dependency: {name}")
    return env


def archive_members(path):
    # inspect_inputs already verified this archive's stored size and digest.
    with path.open("rb") as stream:
        gate.require(stream.read(8) == b"!<arch>\n", "expected a regular archive")
    names = subprocess.check_output(["ar", "t", path], text=True).splitlines()
    gate.require(names and len(names) == len(set(names)), "missing or duplicate archive member")
    members = {}
    for name in names:
        gate.require(re.fullmatch(r"[\w.][\w.+-]*\.o", name), "unexpected archive member")
        data = subprocess.check_output(["ar", "p", path, name])
        gate.require(data.startswith(b"\x7fELF\2\1") and data[16:20] == b"\1\0>\0", "wrong member ELF")
        obj = path.parent / "member.o"
        obj.write_bytes(data)
        length, values = gate.dwarf(obj)
        members[name] = dict(sha256=hashlib.sha256(data).hexdigest(),
                             debug_info_bytes=length, producers=values)
    return members


def verify(root, cpv, scratch, baseline=False):
    env = settings(root, cpv, baseline)
    args = SimpleNamespace(store=root / "store", scratch=scratch)
    links, excluded, objects, archives, cache = {}, {}, {}, {}, {}
    for path in sorted((root / "records/links-bfd").glob("*.json")):
        raw = gate.regular(root, path.relative_to(root)).read_bytes()
        record = json.loads(raw)
        reason = gate.classify(record, cpv)
        if reason == "configure probe":
            excluded[path.name] = reason
            continue
        name = Path(record["output"]).name
        gate.require(not reason and record["env"]["EBUILD_PHASE"] == "compile",
                     f"unexpected link {name}: {reason}")
        gate.require(name not in links, f"ambiguous link: {name}")
        try:
            direct = gate.inspect_inputs(replay, args, record, cache, objects)
        except ValueError as error:
            raise ValueError(f"{name}: {error}") from error
        libs = {}
        for item in record["inputs"]:
            target = os.path.normpath(os.path.join(record["cwd"], item["path"]))
            if target.startswith(f"/var/tmp/portage/{cpv}/") and target.endswith(".a"):
                digest = item["sha256"]
                libs[Path(target).name] = digest
                if digest not in archives:
                    archives[digest] = archive_members(scratch / digest)
        links[name] = dict(record=path.name, capture_sha256=hashlib.sha256(raw).hexdigest(),
                           output_sha256=record["output_sha256"], direct=direct, archives=libs)
    missing = REQUIRED[cpv] - links.keys()
    gate.require(not missing, f"missing required links {sorted(missing)}")
    if cpv == "app-editors/nedit-5.8":
        gate.require(set(links["nedit"]["archives"]) == {"libNUtil.a", "libXmL.a", "libXlt.a"}
                     and set(links["nc"]["archives"]) == {"libNUtil.a"}, "missing NEdit libraries")
    # gate.dwarf checks the last optimization and enabled debug level. Also
    # require literal -g and the recorded package-specific compiler options.
    expected = {"-g", *env["CFLAGS"].split()[3:]}
    for obj in [*objects.values(), *(m for a in archives.values() for m in a.values())]:
        for producer in obj["producers"]:
            gate.require(expected <= set(producer.split()), f"wrong producer: {producer}")
    return dict(cpv=cpv, effective=env, links=links, objects=objects,
                archives=archives, excluded=excluded)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cpv", choices=REQUIRED)
    parser.add_argument("corpus", type=Path)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        report = verify(args.corpus.resolve(), args.cpv, Path(tmp), args.baseline)
        print(json.dumps(report, indent=2, sort_keys=True))
