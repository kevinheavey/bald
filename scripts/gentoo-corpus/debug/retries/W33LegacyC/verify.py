"""Check one W33LegacyC target in a fresh offline Gentoo guest."""

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from types import SimpleNamespace

import check_capture as gate
import replay

PINS = json.loads(Path(__file__).with_name("inputs.json").read_bytes())
OUTPUTS = {
    "app-misc/splitvt-1.6.6_p7": "splitvt",
    "app-mobilephone/sobexsrv-1.0.1-r3": "sobexsrv",
    "games-mud/tf-5.0_beta8_p8-r1": "tf",
    "media-gfx/gphotofs-1.0": "gphotofs",
}
OBJECTS = {
    "splitvt": "splitvt misc utmp vt100 videomem terminal vttest vtmouse parserc lock cut-paste",
    "sobexsrv": "obexsrv util sdp fs pathcheck",
    "tf": ("attr command dstring expand expr help history keyboard macro main malloc output "
           "pattern process search signals socket tfio tty util variable world"),
    "gphotofs": "gphotofs-gphotofs",
}
FLAGS = dict(CFLAGS=gate.DEFAULT, CXXFLAGS=gate.DEFAULT, LDFLAGS=gate.LDFLAGS)


def check_installed(installed, required):
    packages = {p["cpv"]: p for p in installed}
    gate.require(len(packages) == len(installed), "duplicate installed package")
    for name in required:
        expected = PINS["binaries"][name]
        pkg = packages.pop(name, {})
        gate.require(pkg.get("BINPKGMD5") == expected["md5"]
                     and pkg.get("SLOT") == expected["slot"]
                     and pkg.get("BUILD_TIME") == expected["build_time"]
                     and sorted(pkg["USE"].split()) == sorted(expected["use"].split()),
                     f"wrong or missing binary {name}")
    # Reconstruct packages.parquet's splitvt snapshot, which has only the pilot base.
    fields = ("USE", "SLOT", "BUILD_TIME", "BINPKGMD5")
    base = [[name, {k: pkg.get(k) for k in fields}] for name, pkg in sorted(packages.items())]
    digest = hashlib.sha256(json.dumps(base).encode()).hexdigest()
    gate.require(digest == PINS["inventory_sha256"], "base inventory mismatch")


def metadata(root, cpv):
    job = PINS["targets"][cpv]
    gate.metadata(root, cpv, FLAGS)
    effective = json.loads(gate.regular(root, "effective.json").read_bytes())
    archives = gate.regular(root, "archives").read_text().split()
    hashes = {Path(p).name: h for p, h in job["archives"].items()}
    gate.require(archives == effective["A"].split() and sorted(archives) == sorted(hashes),
                 "wrong compile A")
    lines = gate.regular(root, "distfiles.sha256").read_text().splitlines()
    gate.require(sorted(lines) == sorted(f"{h}  {p}" for p, h in hashes.items()),
                 "wrong distfile SHA-256")
    gate.require(sorted(effective["USE"].split()) == sorted(job["use"].split()), "wrong USE")
    gate.require(effective["CHOST"] == "x86_64-pc-linux-gnu" and effective["LICENSE"] == "GPL-2"
                 and not effective["RESTRICT"], "unexpected target settings")
    installed = json.loads(gate.regular(root, "records/installed.json").read_bytes())
    check_installed(installed["packages"], job["dependencies"])
    return effective, installed["input_owners"]


def select(root, cpv):
    found, excluded = [], {}
    for path in sorted((root / "records/links-bfd").glob("*.json")):
        record = json.loads(gate.regular(root, path.relative_to(root)).read_bytes())
        reason = gate.classify(record, cpv)
        if reason == "configure probe":
            excluded[path.name] = reason
            continue
        gate.require(reason is None and record["env"]["EBUILD_PHASE"] == "compile",
                     f"unexpected link {path.name}: {reason}")
        if OUTPUTS[cpv] == "tf" and record["output"] == "makehelp":
            excluded[path.name] = "help index generator"
            continue
        gate.require(record["output"] == OUTPUTS[cpv], f"unexpected output {record['output']}")
        found.append((path.name, record))
    gate.require(len(found) == 1, "missing or duplicate final link")
    path, record = found[0]
    return path, record, excluded


def relink(root, record):
    """Replay this non-LTO link in a mount-free chroot inside the clean Docker guest."""
    gate.require(Path("/.dockerenv").exists(), "only inside the verification container")
    linker = Path(replay.REFERENCE["ref-bfd"][0])
    gate.require(replay.sha256(linker) == gate.LINKER, "wrong ld.bfd")
    links = replay.base_root_links(Path("/"))
    gate.require(record.get("root_symlinks", links) == links, "wrong root symlinks")
    with tempfile.TemporaryDirectory() as tmp:
        fs = Path(tmp)
        problems = replay.restore(record, root / "store", fs, links)
        gate.require(not problems, str(problems))
        # Supply only the trusted base loader and the linker's own dependencies.
        tools = fs / "tools"
        tools.mkdir()
        loader = Path("/lib64/ld-linux-x86-64.so.2")
        listing = subprocess.check_output([loader, "--list", linker], text=True)
        for path in [loader, linker, *map(Path, re.findall(r"=> (/\S+)", listing))]:
            shutil.copy(path, tools / path.name)
        fs.chmod(0o755)
        work = fs / record["cwd"].lstrip("/")
        os.chown(work, 65534, 65534)
        output = work / record["output"]
        gate.require(not output.exists() and not output.is_symlink(), "output already exists")

        def enter():
            os.chroot(fs)
            os.chdir(record["cwd"])
            os.setgroups([])
            os.setgid(65534)
            os.setuid(65534)

        env = {k: record["env"][k] for k in replay.LINKER_ENV if k in record["env"]}
        subprocess.run(["/tools/" + loader.name, "--library-path", "/tools",
                        "/tools/ld.bfd", *record["args"]], env=env, preexec_fn=enter,
                       stdout=subprocess.DEVNULL, timeout=120, check=True)
        actual = replay.sha256(output)
        gate.require(actual == record["output_sha256"]
                     and output.stat().st_size == record["output_size"], "replay output mismatch")
        with output.open("rb") as stream:
            header = stream.read(20)
        kind = {"exec": 2, "dyn": 3}[record["output_kind"]]
        gate.require(header.startswith(b"\x7fELF\x02\x01")
                     and header[16:20] == bytes([kind, 0, 62, 0]), "wrong ELF kind")
        return actual


def check_objects(output, direct, objects):
    names = [name + ".o" for name in OBJECTS[output].split()]
    gate.require(sorted(d["path"] for d in direct) == sorted(names), "wrong direct objects")
    standard = "C17" if output in ("splitvt", "tf") else "C23"
    for entry in direct:
        # gate.inspect_inputs already checked the last -O and debug-enabling options.
        for producer in objects[entry["sha256"]]["producers"]:
            words = producer.split()
            gate.require("-g" in words and words[:4] == ["GNU", standard, "16.2.1", "20260926"],
                         f"wrong producer: {producer}")
            if standard == "C17":
                gate.require("-std=gnu17" in words, f"missing GNU17: {producer}")


def check_libraries(cpv, inputs, owners):
    for path, expected in PINS["targets"][cpv].get("libraries", {}).items():
        matches = [item for item in inputs if os.path.normpath(item["path"]) == path]
        gate.require(len(matches) == 1 and matches[0]["sha256"] == expected["sha256"]
                     and owners.get(matches[0]["path"]) == expected["owner"],
                     f"wrong or missing release library {path}")


def verify(root, cpv):
    effective, owners = metadata(root, cpv)
    name, record, excluded = select(root, cpv)
    check_libraries(cpv, record["inputs"], owners)
    objects = {}
    with tempfile.TemporaryDirectory() as tmp:
        args = SimpleNamespace(store=root / "store", scratch=Path(tmp))
        direct = gate.inspect_inputs(replay, args, record, {}, objects)
    check_objects(record["output"], direct, objects)
    return dict(cpv=cpv, replay_sha256=relink(root, record), effective=effective, record=name,
                archives=PINS["targets"][cpv]["archives"],
                record_sha256=replay.sha256(root / "records/links-bfd" / name),
                output=record["output"], sha256=record["output_sha256"],
                direct=direct, objects=objects, excluded=excluded)


if __name__ == "__main__":
    print(json.dumps(verify(Path(sys.argv[1]), sys.argv[2]), indent=2, sort_keys=True))
