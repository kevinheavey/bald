"""Verify and replay one wx capture inside a clean, offline pilot container."""

import filecmp
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_capture as gate
from check_capture import require
import replay

BASE = "856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843"
BFD = Path(replay.REFERENCE["ref-bfd"][0])
PLUGIN = "/usr/libexec/gcc/x86_64-pc-linux-gnu/16/liblto_plugin.so"


def settings(root, plan):
    cpv = plan["cpv"]
    expected = dict(CFLAGS=gate.DEFAULT, LDFLAGS=gate.LDFLAGS)
    flags = gate.metadata(root, cpv, expected)
    # The original openyahtzee ebuild appends the C++ language standard.
    suffix = " -std=c++11" if cpv == "games-board/openyahtzee-1.9.3-r3" else ""
    require(flags["CXXFLAGS"] == gate.DEFAULT + suffix, "unexpected CXXFLAGS")
    effective = json.loads(gate.regular(root, "effective.json").read_bytes())
    archives = gate.regular(root, "archives").read_text().split()
    require(archives and archives == effective["A"].split()
            and sorted(archives) == sorted(a["file"] for a in plan["archives"]), "compile A mismatch")
    require(sorted(effective["USE"].split()) == sorted(plan["use"].split()), "target USE mismatch")
    require(effective["CHOST"] == "x86_64-pc-linux-gnu", "unexpected CHOST")
    rows = json.loads(gate.regular(root, "records/installed.json").read_bytes())["packages"]
    actual = {p["cpv"]: p for p in rows}
    require(len(rows) == len(actual) and actual.keys() == plan["installed"].keys(),
            "unexpected installed package set")
    for name, fields in plan["installed"].items():
        for key in ("USE", "SLOT", "BUILD_TIME", "BINPKGMD5"):
            require(actual[name][key] == fields[key], f"wrong {key} for {name}")
    return effective


def candidate(record, cpv):
    reason = gate.classify(record, cpv)
    phase = record["env"]["EBUILD_PHASE"]
    if phase == "configure" and reason == "configure probe" and record["output"] in ("a.out", "conftest"):
        return reason
    if (cpv == "app-editors/wxhexeditor-0.24-r4" and phase in ("pretend", "setup")
            and record["output"] == f"/var/tmp/portage/{cpv}/temp/test-tc-openmp"):
        return "OpenMP toolchain probe"
    require(reason is None and phase == "compile", f"unexpected {phase} link: {reason}")
    for item in record["inputs"] + record["response_files"]:
        require("sha256" in item and "error" not in item, f"incomplete capture: {item}")
    return None


def check_objects(record, direct, objects):
    # All six known links use plain object operands. Include each package
    # object, without counting crt files from the base as debug coverage.
    def absolute(path):
        return os.path.normpath(os.path.join(record["cwd"], path))

    expected = sorted(absolute(a) for a in record["args"]
                      if a.endswith((".o", ".lo", ".obj")) and not a.startswith("-")
                      and not absolute(a).startswith(("/usr/", "/lib/", "/lib64/")))
    require(expected and expected == sorted(absolute(o["path"]) for o in direct),
            "incomplete direct object coverage")
    for obj in direct:
        for producer in objects[obj["sha256"]]["producers"]:
            require("-g" in producer.split(), f"missing literal -g: {producer}")


def linked_dwarf(reference, direct, objects):
    size, producers = gate.dwarf(reference)
    expected = [p for obj in direct for p in objects[obj["sha256"]]["producers"]]
    require(sorted(producers) == sorted(expected), "linked DWARF disagrees with direct objects")
    return dict(debug_info_bytes=size, compilation_units=len(producers))


def copy_linker(dest):
    # ldd only inspects the pilot linker. No target binary is loaded or run.
    require(replay.sha256(BFD) == gate.LINKER, "wrong reference linker")
    dest.mkdir()
    shutil.copy(BFD, dest)
    libraries = subprocess.check_output(["/usr/bin/ldd", BFD], text=True)
    for name in re.findall(r"\s(/\S+)\s+\(0x", libraries):
        shutil.copy(name, dest)
    require((dest / "ld-linux-x86-64.so.2").is_file(), "missing BFD loader")


def compare(rebuilt, reference, record):
    size = record["output_size"]
    require(reference.stat().st_size == rebuilt.stat().st_size == size, "ELF size differs")
    with rebuilt.open("rb") as stream:
        header = stream.read(20)
    kind = {"exec": 2, "dyn": 3}[record["output_kind"]]
    require(header.startswith(b"\x7fELF\x02\x01") and header[16:20] == bytes([kind, 0, 62, 0]),
            "wrong ELF machine or kind")
    digest = replay.sha256(rebuilt)
    require(digest == record["output_sha256"] and filecmp.cmp(reference, rebuilt, shallow=False),
            "BFD replay differs from captured output")
    return digest


def link(record, store, reference, root):
    # Recreate only recorded files, merged-/usr links and a private loader
    # bundle. No search through the installed build dependencies or work tree.
    links = replay.base_root_links(Path("/"))
    require(record.get("root_symlinks", links) == links, "unexpected root links")
    args = record["args"]
    require(record["argv0"] == "ld" and not record["response_files"] and args[:2] == ["-plugin", PLUGIN]
            and not any(a.startswith(("@", "-plugin=", "--plugin=")) or a in ("-plugin", "--plugin")
                        for a in args[2:]), "unexpected plugin or response file")
    problems = replay.restore(record, store, root, links)
    require(not problems, f"incomplete restore: {problems}")
    require(replay.sha256(root / PLUGIN[1:]) == replay.sha256(Path(PLUGIN)), "wrong GCC plugin")
    copy_linker(root / "corpus-tool")
    cwd = root / record["cwd"].lstrip("/")
    require(cwd.resolve(strict=True) == cwd, "indirect working directory")
    out = cwd / record["output"]
    require(not os.path.lexists(out), "restored output already exists")
    os.chown(cwd, 65534, 65534)

    def isolate():
        os.chroot(root)
        os.chdir(record["cwd"])
        os.setgroups([])
        os.setgid(65534)
        os.setuid(65534)

    env = {k: v for k, v in record["env"].items() if k in replay.LINKER_ENV}
    command = ["/corpus-tool/ld-linux-x86-64.so.2", "--inhibit-cache",
               "--library-path", "/corpus-tool", "--argv0", record["argv0"], "/corpus-tool/ld.bfd", *args]
    proc = subprocess.run(command, env=dict(env, LC_ALL="C"), preexec_fn=isolate,
                          capture_output=True, timeout=120)
    require(proc.returncode == 0, f"BFD exit {proc.returncode}: {proc.stderr[:1500]!r}")
    return compare(gate.regular(cwd, record["output"]), reference, record)


def verify(root, plan):
    cpv = plan["cpv"]
    effective = settings(root, plan)
    outputs, excluded, objects, cache = {}, {}, {}, {}
    directory = root / "records/links-bfd"
    require(directory.resolve(strict=True) == directory, "unsafe links directory")
    with tempfile.TemporaryDirectory() as scratch:
        args = SimpleNamespace(store=root / "store", scratch=Path(scratch))
        for path in sorted(directory.glob("*.json")):
            file = gate.regular(directory, path.name)
            before = replay.sha256(file)
            record = json.loads(file.read_bytes())
            output = record["output"]
            reason = candidate(record, cpv)
            if reason:
                excluded[path.name] = dict(output=output, reason=reason, exit=record["exit"],
                                           phase=record["env"]["EBUILD_PHASE"])
                continue
            require(output in plan["outputs"] and output not in outputs, f"unexpected link: {output}")
            direct = gate.inspect_inputs(replay, args, record, cache, objects)
            check_objects(record, direct, objects)
            reference = gate.regular(root, "reference/" + output)
            with tempfile.TemporaryDirectory(dir=scratch) as tmp:
                fresh = Path(tmp) / "root"
                fresh.mkdir()
                digest = link(record, args.store, reference, fresh)
            require(replay.sha256(file) == before, "record changed during replay")
            role = "shipped" if output == plan["outputs"][0] else "build-internal"
            outputs[output] = dict(record=path.name, case_id=gate.case_id(record), release_role=role,
                                   input_count=len(record["inputs"]),
                                   capture_sha256=before, reference_exit=record["exit"],
                                   reference_sha256=record["output_sha256"], exit=0,
                                   output_sha256=digest, size=record["output_size"],
                                   linker="ref-bfd", linker_sha256=gate.LINKER, base_tar_sha256=BASE,
                                   status="identical", direct_objects=direct,
                                   dwarf=linked_dwarf(reference, direct, objects))
    require(set(outputs) == set(plan["outputs"]), "missing target output")
    return dict(ok=True, cpv=cpv, effective=effective, installed=len(plan["installed"]),
                archives=plan["archives"], outputs=outputs, excluded=excluded, objects=objects)


if __name__ == "__main__":
    seed, = sys.argv[1:]
    plan = json.loads(Path("/worker", seed + ".json").read_bytes())
    try:
        report = verify(Path("/") / seed, plan)
        print(plan["cpv"], "verified", len(report["objects"]), "objects,",
              len(report["outputs"]), "identical BFD replays", file=sys.stderr)
    except Exception as exc:
        report = dict(ok=False, cpv=plan["cpv"], error=f"{type(exc).__name__}: {exc}")
        print(plan["cpv"], report["error"], file=sys.stderr)
    print(json.dumps(report, sort_keys=True, indent=2))
    sys.exit(0 if report["ok"] else 1)
