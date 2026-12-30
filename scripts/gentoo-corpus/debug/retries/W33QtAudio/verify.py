"""Check one raw QtAudio capture without executing the linked application."""
from collections import Counter
import json
import os
import re
from pathlib import Path
import shlex
import sys
from tempfile import TemporaryDirectory
from types import SimpleNamespace

from stage import DEBUG, TARGETS, checked_plan, qt
import check_capture as gate
from check_capture import require

sys.path.insert(0, str(DEBUG.parent))
import replay


def select(records, cpv):
    accepted, excluded = [], []
    for name, record in records:
        reason = gate.classify(record, cpv)
        if reason:
            excluded.append(dict(record=name, output=record["output"], reason=reason,
                                 exit=record["exit"]))
        else:
            require(record["output"] == "src/" + TARGETS[cpv]["output"], "unexpected link output")
            require(record["env"]["EBUILD_PHASE"] == "compile", "unexpected link phase")
            accepted.append((name, record))
    require(len(accepted) == 1, "expected exactly one final link")
    return *accepted[0], excluded


def check_archives(expected, effective, raw):
    observed = {tuple(line.split()) for line in raw.splitlines()}
    require(observed == {(expected,)} and effective.split() == [expected], "compile A mismatch")


def check_flags(argv, context):
    opts = [arg for arg in argv if arg.startswith("-O")]
    debug = [arg for arg in argv if re.fullmatch(r"-g(?:gdb)?[0-3]?", arg)]
    require(opts[-1:] == ["-O0"] and debug[-1:] == ["-g"],
            f"wrong final compiler flags for {context}")


def check_commands(commands, cwd, direct):
    def absolute(directory, path):
        return os.path.normpath(os.path.join(directory, path))

    compiled = []
    for entry in commands:
        argv = shlex.split(entry["command"])
        directory = entry["directory"]
        output = absolute(directory, entry["output"])
        # CMake exports an absolute output but passes -o relative to its build directory.
        require("-c" in argv and argv.count("-o") == 1 and argv[-1] != "-o"
                and absolute(directory, argv[argv.index("-o") + 1]) == output,
                "unexpected compile command")
        check_flags(argv, output)
        compiled.append(output)
    linked = [absolute(cwd, item["path"]) for item in direct]
    require(compiled and Counter(compiled) == Counter(linked), "compile and link objects differ")


def check_packages(installed, providers):
    packages = {p["cpv"]: p for p in installed}
    require(len(packages) == len(installed), "duplicate installed CPV")
    for name, dep in providers.items():
        package = packages[name]
        require(all(dep[k] and dep[k] == package[k] for k in ("BINPKGMD5", "SLOT", "BUILD_TIME"))
                and set(package["USE"].split()) == set(dep["USE"].split()),
                f"wrong binary variant for {name}")


def verify(plan_path, root):
    plan = checked_plan(plan_path)

    def file(name):
        return gate.regular(root, name)

    recipe = plan["recipe"]
    cpv = recipe["cpv"]
    require(cpv in TARGETS and plan["release"] == qt.REV and plan["pilot"] == qt.PILOT
            and recipe["revision"] == qt.sources.REV, "wrong recipe")
    require((plan_path.parent / "guest.status").read_text().strip() == "0", "guest failed")
    require(file("linker.sha256").read_text().split()[0] == plan["linker"] == gate.LINKER,
            "wrong GNU linker")
    require(plan["release_ldflags"] == gate.LDFLAGS, "wrong release LDFLAGS")
    flags = gate.metadata(root, cpv, dict(CFLAGS=gate.DEFAULT, CXXFLAGS=gate.DEFAULT,
                                          LDFLAGS=gate.LDFLAGS))
    effective = json.loads(file("effective.json").read_bytes())
    archive, = recipe["archives"]
    check_archives(archive["file"], effective["A"], file("archives").read_text())
    require(set(effective["USE"].split()) == set(plan["use"].split()), "target USE mismatch")
    installed = json.loads(file("records/installed.json").read_bytes())
    check_packages(installed["packages"], plan["providers"])
    links = root / "records/links-bfd"
    require(links.resolve(strict=True) == links and links.is_dir(), "unsafe links directory")
    records = ((path.name, json.loads(file(path.relative_to(root)).read_bytes()))
               for path in sorted(links.glob("*.json")))
    name, record, excluded = select(records, cpv)
    check_flags(shlex.split(record["env"]["COLLECT_GCC_OPTIONS"]), record["output"])
    elf = file("final.elf")
    require(elf.stat().st_size == record["output_size"]
            and replay.sha256(elf) == record["output_sha256"], "final ELF mismatch")
    objects = {}
    with TemporaryDirectory() as tmp:
        args = SimpleNamespace(scratch=Path(tmp), store=root / "store")
        direct = gate.inspect_inputs(replay, args, record, {}, objects)
    check_commands(json.loads(file("compile_commands.json").read_bytes()), record["cwd"], direct)
    length, producers = gate.dwarf(elf)
    for producer in producers:
        check_flags(producer.split(), "DW_AT_producer")
    expected = [p for item in direct for p in objects[item["sha256"]]["producers"]]
    require(Counter(expected) == Counter(producers), "final ELF and direct object producers differ")
    return dict(cpv=cpv, A=effective["A"], source_sha256=archive["sha256"], flags=flags,
                linker_sha256=plan["linker"], plan_sha256=TARGETS[cpv]["plan_sha256"],
                use=effective["USE"], providers=len(plan["providers"]), record=name,
                capture_sha256=replay.sha256(file("records/links-bfd/" + name)),
                output=record["output"], output_sha256=record["output_sha256"],
                debug_info_bytes=length, producers=producers, direct_objects=direct,
                objects=objects, excluded=excluded)


if __name__ == "__main__":
    result = verify(Path(sys.argv[1]), Path(sys.argv[2]).resolve())
    print(json.dumps(result, sort_keys=True, indent=2))
