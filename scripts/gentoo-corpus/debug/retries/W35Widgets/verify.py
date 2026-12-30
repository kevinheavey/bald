"""Validate raw captures and replay BFD inside a separate, offline Gentoo guest."""

import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from types import SimpleNamespace

import check_capture as gate
from check_capture import require
import replay

BFD = Path(replay.REFERENCE["ref-bfd"][0])
PLUGIN = Path("/usr/libexec/gcc/x86_64-pc-linux-gnu/16/liblto_plugin.so")
VALA = {"dev-libs/granite-7.7.0", "dev-libs/libgnome-games-support-2.0.2"}
TOOLS = {"dev-python/cython-3.3.1", "dev-python/lxml-6.1.3"}
TESTS = {
    "dev-libs/gdl-3.40.0-r2": {"test-dock"},
    "dev-libs/libgnome-games-support-2.0.2": {"libgnome-games-support-tests"},
    "dev-libs/libmateweather-1.28.2": {"test_metar", "test_locations", "test_sun_moon"},
    "dev-libs/libtimezonemap-0.4.6_p7": {"test-timezone"},
}
SCANNERS = {"dev-libs/gdl-3.40.0-r2": "Gdl-3", "dev-libs/libtimezonemap-0.4.6_p7": "TimezoneMap-1.0"}


def roles(plan):
    cpv = plan["cpv"]
    result = {name: "test" for name in TESTS.get(cpv, ())}
    if cpv in SCANNERS:
        result[SCANNERS[cpv]] = "introspection helper"
    result[plan["library"]] = "library"
    return result


def metadata(root, plan):
    def text(name):
        return gate.regular(root, name).read_text().strip()

    cpv = plan["cpv"]
    require(text("status") == "0", "failed compile")
    effective = json.loads(text("effective.json"))
    require(sorted(text("archives").split()) == sorted(plan["archives"])
            == sorted(effective["A"].split()) and plan["archives"], "compile A mismatch")
    require(json.loads(text("archive_sha256.json")) == plan["archives"], "archive digest mismatch")
    require(sorted(effective["USE"].split()) == sorted(plan["use"].split()), "target USE mismatch")
    cflags = gate.DEFAULT + (" -Wno-incompatible-pointer-types" if cpv in VALA else "")
    require(effective["CFLAGS"] == cflags and effective["CXXFLAGS"] == gate.DEFAULT,
            "unexpected compiler flags")
    require(effective["LDFLAGS"] == plan["ldflags"] == gate.LDFLAGS, "unexpected LDFLAGS")
    require(effective["CHOST"] == "x86_64-pc-linux-gnu", "unexpected CHOST")

    installed = json.loads(text("records/installed.json"))
    require(installed["target"] == cpv, "wrong installed target")
    require(sorted(installed["target_distfiles"]) == sorted(plan["archives"]), "Portage archive mismatch")
    packages = {p["cpv"]: p for p in installed["packages"]}
    rebuilt = TOOLS if cpv == "dev-libs/libmateweather-1.28.2" else set()
    require(set(plan["binaries"]) | rebuilt <= packages.keys(), "missing installed dependencies")
    require(cpv not in packages and len(packages) == len(installed["packages"]), "unexpected VDB")
    for name, row in packages.items():
        pin = plan["dependencies"][name]
        require(row["SLOT"] == pin["SLOT"] and sorted(row["USE"].split()) == sorted(pin["USE"].split()),
                f"wrong SLOT or USE for {name}")
        if name in rebuilt:
            require(not row.get("BINPKGMD5"), f"expected a source build of {name}")
        else:
            require(row.get("BINPKGMD5") == pin["BINPKGMD5"] and row["BUILD_TIME"] == pin["BUILD_TIME"],
                    f"wrong binary for {name}")
    return effective, installed


def tools():
    # Resolve dependencies only for the pinned linker in the pristine base.
    require(replay.sha256(BFD) == gate.LINKER, "wrong GNU BFD")
    lines = subprocess.check_output(["ldd", BFD], text=True).splitlines()
    return [BFD, *(Path(word) for line in lines for word in line.split() if word.startswith("/"))]


def compare(record, output, original):
    require(output.is_file() and not output.is_symlink(), "no regular replay output")
    with output.open("rb") as stream:
        header = stream.read(20)
    kind = {"dyn": 3, "exec": 2}[record["output_kind"]]
    require(header.startswith(b"\x7fELF\x02\x01") and header[16:20] == bytes([kind, 0, 62, 0]),
            "wrong replayed ELF kind or architecture")
    digest = replay.sha256(output)
    require(output.stat().st_size == record["output_size"] and digest == record["output_sha256"],
            f"replayed bytes differ for {record['output']}")
    require(not original.stat().st_mode & 0o111, "executable original in evidence")
    require(output.read_bytes() == original.read_bytes(), "different original ELF bytes")
    return digest


def relink(record, store, bundle, root, original):
    # No original build directory, dependency installation or implicit base search.
    links = replay.base_root_links(Path("/"))
    require(record.get("root_symlinks", links) == links, "unexpected root symlinks")
    problems = replay.restore(record, store, root, links)
    require(not problems, str(problems))
    for item in record["inputs"] + record["response_files"]:
        path = os.path.normpath(os.path.join(record["cwd"], item["path"]))
        resolved = root / item.get("real", path).lstrip("/")
        require(replay.sha256(resolved) == item["sha256"], f"wrong restored input {path}")
    plugin = root / PLUGIN.relative_to("/")
    require(replay.sha256(plugin) == replay.sha256(PLUGIN), "wrong GCC linker plugin")
    args = record["args"]
    require(args[:2] == ["-plugin", str(PLUGIN)] and not record["response_files"]
            and not any(re.match(r"@|--?plugin(?:=|$)", a) for a in args[2:]), "unexpected plugin or response")
    require(not replay.has_gcc_lto_ir(record, root), "unexpected LTO")
    tool = root / "bfd"
    tool.mkdir()
    for source in bundle:
        shutil.copy2(source, tool / source.name)
    dest = os.path.normpath(os.path.join(record["cwd"], record["output"]))
    require(dest.startswith(f"/var/tmp/portage/{record['env']['CATEGORY']}/{record['env']['PF']}/work/"),
            "unexpected output path")
    output = root / dest.lstrip("/")
    require(not output.exists() and not output.is_symlink(), "pre-existing output")
    os.chown(output.parent, 65534, 65534)
    root.chmod(0o755)

    def enter():
        os.chroot(root)
        os.chdir(record["cwd"])
        os.setgroups([])
        os.setgid(65534)
        os.setuid(65534)

    command = ["/bfd/ld-linux-x86-64.so.2", "--inhibit-cache", "--library-path", "/bfd",
               "/bfd/ld.bfd", *record["args"]]
    env = {k: v for k, v in record["env"].items() if k in replay.LINKER_ENV}
    proc = subprocess.run(command, preexec_fn=enter, env=dict(env, LC_ALL="C"),
                          capture_output=True, timeout=120)
    require(proc.returncode == 0, f"GNU ld failed: {proc.stderr[:1000]!r}")
    return compare(record, output, original)


def verify(root, plan):
    cpv = plan["cpv"]
    effective, installed = metadata(root, plan)
    expected = roles(plan)
    vdb = Path("/var/db/pkg")
    base = {str(p.parent.relative_to(vdb)) for p in vdb.glob("*/*/SLOT")}
    rebuilt = TOOLS if cpv == "dev-libs/libmateweather-1.28.2" else set()
    require({p["cpv"] for p in installed["packages"]} == base | plan["binaries"].keys() | rebuilt,
            "installed package set differs from base and staged dependencies")
    owners = installed["input_owners"]
    require(set(owners.values()) <= {p["cpv"] for p in installed["packages"]},
            "uninstalled input owner")
    cache, objects, outputs, excluded = {}, {}, {}, {}
    bundle = tools()
    with tempfile.TemporaryDirectory() as tmp:
        args = SimpleNamespace(scratch=Path(tmp), store=root / "store")
        for file in sorted((root / "records/links-bfd").glob("*.json")):
            record = json.loads(gate.regular(root, file.relative_to(root)).read_bytes())
            reason = gate.classify(record, cpv)
            name = Path(record["output"]).name
            if reason == "configure probe":
                excluded[file.name] = dict(reason=reason, exit=record["exit"])
                continue
            require(reason is None and record["env"]["EBUILD_PHASE"] == "compile",
                    f"unexpected link {name}: {reason}")
            require(name in expected and name not in outputs, f"unexpected output {name}")
            direct = gate.inspect_inputs(replay, args, record, cache, objects)
            linked = {owners[p] for item in record["inputs"] for p in (item["path"], item.get("real"))
                      if p in owners}
            if expected[name] == "library":
                gtk = "gui-libs/gtk-4.22.5-r1" if cpv in VALA else "x11-libs/gtk+-3.24.52"
                require({"dev-libs/glib-2.88.4-r1", "x11-libs/pango-1.58.2", "x11-libs/cairo-1.18.4-r1", gtk}
                        <= linked, "missing pinned library input owner")
            original = gate.regular(root, "originals/" + name)
            with tempfile.TemporaryDirectory(dir=tmp) as work:
                actual = relink(record, args.store, bundle, Path(work), original)
            length, producers = gate.dwarf(original)
            units = [p for obj in direct for p in objects[obj["sha256"]]["producers"]]
            require(sorted(producers) == sorted(units), f"linked DWARF producers differ for {name}")
            outputs[name] = dict(record=file.name, case_id=gate.case_id(record),
                                 capture_sha256=replay.sha256(file), role=expected[name],
                                 input_owners=sorted(linked), compared_file=True,
                                 debug_info_bytes=length, compile_units=len(producers),
                                 reference=record["output_sha256"], actual=actual, size=record["output_size"],
                                 direct_objects=direct, status="identical")
    require(outputs.keys() == expected.keys(), f"missing outputs {expected.keys() - outputs.keys()}")
    for obj in objects.values():
        for producer in obj["producers"]:
            require("-g" in producer.split(), f"missing explicit -g in {producer}")
    return dict(cpv=cpv, effective=effective, archive_sha256=plan["archives"], linker_sha256=gate.LINKER,
                outputs=outputs, objects=objects,
                excluded=excluded, installed=len(installed["packages"]), rebuilt=sorted(rebuilt), ok=True)


if __name__ == "__main__":
    require(Path("/.dockerenv").is_file(), "run via run.sh in the disposable guest")
    job = json.loads(Path("/seed/plan.json").read_bytes())
    print(json.dumps(verify(Path("/capture"), job), indent=2, sort_keys=True))
