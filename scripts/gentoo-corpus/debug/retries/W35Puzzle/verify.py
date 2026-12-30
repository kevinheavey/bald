"""Check one private capture and replay each compile link inside a new Gentoo guest."""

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

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_capture as gate
from check_capture import regular, require
import replay


BFD = Path(replay.REFERENCE["ref-bfd"][0])
PLUGIN = Path("/usr/libexec/gcc/x86_64-pc-linux-gnu/16/liblto_plugin.so")
LOADER = "ld-linux-x86-64.so.2"
GWELED = "games-puzzle/gweled-0.9.1-r3"
# All compile outputs of the five pinned recipes. Only the first is shipped.
OUTPUTS = {
    "games-arcade/gnome-robots-40.0": ("src/gnome-robots",),
    "games-board/four-in-a-row-3.38.1-r1": ("src/four-in-a-row", "src/four-in-a-row-tests"),
    "games-board/iagno-3.38.1-r1": ("src/iagno", "src/iagno-tests", "src/iagno-perfs-tests-generator"),
    "games-puzzle/gnome-taquin-3.38.1-r1": ("src/gnome-taquin", "src/taquin_tests"),
    GWELED: ("gweled",),
}


def metadata(root, plan):
    cpv = plan["cpv"]
    gate.metadata(root, cpv, {"CXXFLAGS": gate.DEFAULT, "LDFLAGS": gate.LDFLAGS})
    effective = json.loads(regular(root, "effective.json").read_bytes())
    # vala_setup appends this warning flag to CFLAGS only.
    expected = gate.DEFAULT.split()
    if cpv != GWELED:
        expected.append("-Wno-incompatible-pointer-types")
    require(effective["CFLAGS"].split() == expected, "wrong effective CFLAGS")
    require(effective["CHOST"] == "x86_64-pc-linux-gnu", "wrong CHOST")
    require(sorted(effective["USE"].split()) == sorted(plan["use"].split()), "wrong target USE")
    require(not effective["RESTRICT"].strip(), "unexpected target restrictions")
    recipe = plan["recipe"]
    entry, = recipe["archives"]
    name = entry["file"]
    require(entry["cpv"] == recipe["cpv"] == cpv and effective["A"].split() == [name]
            and regular(root, "archives").read_text().split() == [name], "wrong compile A")
    require(effective["LICENSE"] == entry["license"], "unexpected effective LICENSE")
    hashes = json.loads(regular(root, "distfiles.json").read_bytes())
    require(hashes == {name: entry["sha256"]}, "distfile digest mismatch")
    installed = json.loads(regular(root, "records/installed.json").read_bytes())
    vdb = {p["cpv"]: p for p in installed["packages"]}
    require(len(vdb) == len(installed["packages"]) and cpv not in vdb, "unexpected VDB")
    pins = plan["base"] | plan["binaries"] | plan["helpers"]
    require(vdb.keys() == pins.keys(), "unexpected installed package set")
    rebuilt = {}
    for dep, pin in pins.items():
        actual = vdb[dep]
        require(actual["SLOT"] == pin["SLOT"]
                and sorted(actual["USE"].split()) == sorted(pin["USE"].split()), f"wrong variant {dep}")
        if dep in plan["helpers"]:
            require(re.fullmatch("[a-f0-9]{32}", actual["BINPKGMD5"])
                    and actual["BUILD_TIME"].isdigit(), f"missing helper evidence {dep}")
            rebuilt[dep] = {k: actual[k] for k in ("SLOT", "USE", "BINPKGMD5", "BUILD_TIME")}
        else:
            require(actual["BINPKGMD5"] == pin["BINPKGMD5"] and actual["BUILD_TIME"] == pin["BUILD_TIME"],
                    f"wrong binary {dep}")
    return effective, rebuilt


def records(root, plan):
    cpv = plan["cpv"]
    expected = OUTPUTS[cpv]
    require(plan["output"] == "/usr/bin/" + Path(expected[0]).name, "wrong release output")
    pkg = re.sub(r"-r\d+$", "", cpv.split("/")[1])
    work = f"/var/tmp/portage/{cpv}/work/{pkg}"
    cwd = work + ("/src" if cpv == GWELED else "-build")
    selected, excluded = {}, {}
    for path in sorted((root / "records/links-bfd").glob("*.json")):
        raw = regular(root, path.relative_to(root)).read_bytes()
        r = json.loads(raw)
        reason = gate.classify(r, cpv)
        if reason == "configure probe" and r["env"]["EBUILD_PHASE"] == "configure":
            excluded[path.name] = reason
            continue
        require(not reason and r["env"]["EBUILD_PHASE"] == "compile"
                and r["cwd"] == cwd and r["output"] in expected, f"unexpected link {path.name}")
        if cpv == GWELED:
            require(r["args"].index("sge_core.o") < r["args"].index("-lm"), "libm must follow sge_core.o")
        require(r["output"] not in selected, "duplicate output")
        selected[r["output"]] = (path, raw, r)
    require(set(selected) == set(expected), f"missing links: {set(expected) - set(selected)}")
    return selected, excluded


def bundle(dest):
    # Only inspect the pinned linker, never a package output. Invoke its own
    # loader directly so that neither patchelf nor a bind mount is needed.
    require(replay.sha256(BFD) == gate.LINKER, "wrong GNU ld.bfd")
    dest.mkdir()
    shutil.copy(BFD, dest)
    lines = subprocess.check_output(["ldd", BFD], text=True).splitlines()
    for line in lines:
        require("not found" not in line, line)
        for path in re.findall(r"/\S+", line):
            shutil.copy(path, dest)
    require((dest / LOADER).is_file(), "missing pinned loader")


def relink(store, record, tools, root):
    """One empty root, without the compiler, dependency installation or build tree."""
    args = record["args"]
    require(not record.get("response_files") and not any(a.startswith("@") for a in args),
            "unexpected response file")
    require(args[:2] == ["-plugin", str(PLUGIN)] and all(
        not a.lstrip("-").startswith("plugin") or a.startswith("-plugin-opt=")
        for a in args[2:]), "unexpected linker plugin argument")
    links = replay.base_root_links(Path("/"))
    require(record.get("root_symlinks", links) == links, "unexpected root links")
    problems = replay.restore(record, store, root, links)
    require(not problems, f"incomplete restoration {problems}")
    require(not replay.has_gcc_lto_ir(record, root), "unsupported LTO input")
    require(replay.sha256(regular(root, PLUGIN.relative_to("/"))) == replay.sha256(PLUGIN),
            "wrong linker plugin")
    shutil.copytree(tools, root / "reference")
    output = regular_output(root, record)
    os.chown(output.parent, 65534, 65534)
    (root / "tmp").mkdir(exist_ok=True)
    (root / "tmp").chmod(0o1777)

    def isolate():
        os.chroot(root)
        os.chdir(record["cwd"])
        os.setgroups([])
        os.setgid(65534)
        os.setuid(65534)

    env = {k: v for k, v in record["env"].items() if k in replay.LINKER_ENV}
    command = ["/reference/" + LOADER, "--inhibit-cache", "--library-path", "/reference",
               "/reference/ld.bfd", *record["args"]]
    result = subprocess.run(command, env=dict(env, LC_ALL="C"), preexec_fn=isolate,
                            capture_output=True, timeout=120)
    require(result.returncode == 0, result.stderr[:2000].decode(errors="replace"))
    return regular(root, output.relative_to(root)).read_bytes()


def regular_output(root, record):
    name = Path(record["output"])
    require(not name.is_absolute() and ".." not in name.parts, "unsafe output")
    output = root / record["cwd"].lstrip("/") / name
    require(output.resolve() == output and not output.exists(), "pre-existing or aliased output")
    return output


def compare(data, reference, record):
    digest = hashlib.sha256(data).hexdigest()
    require(data == reference and digest == record["output_sha256"]
            and len(data) == record["output_size"], "GNU BFD replay differs")
    kind = {"exec": 2, "dyn": 3}[record["output_kind"]]
    require(data.startswith(b"\x7fELF\x02\x01") and data[16:20] == bytes([kind, 0, 62, 0]),
            "wrong replay ELF kind")
    return digest


def verify(root, plan, scratch):
    effective, rebuilt = metadata(root, plan)
    cpv = plan["cpv"]
    selected, excluded = records(root, plan)
    tools = scratch / "bundle"
    bundle(tools)
    args = SimpleNamespace(store=root / "store", scratch=scratch)
    cache, objects, links = {}, {}, {}
    for output, (path, raw, r) in selected.items():
        direct = gate.inspect_inputs(replay, args, r, cache, objects)
        original = regular(root, "references/" + path.stem).read_bytes()
        with tempfile.TemporaryDirectory(dir=scratch) as work:
            empty = Path(work) / "root"
            empty.mkdir()
            actual = relink(args.store, r, tools, empty)
        digest = compare(actual, original, r)
        require(raw == path.read_bytes(), "capture changed during replay")
        role = "game" if output == OUTPUTS[cpv][0] else "auxiliary"
        links[output] = dict(record=path.name, case_id=gate.case_id(r), role=role,
                             capture_sha256=hashlib.sha256(raw).hexdigest(), reference_exit=r["exit"],
                             exit=0, status="identical", reference_sha256=r["output_sha256"],
                             output_sha256=digest, size=len(actual), direct_objects=direct)
        print(cpv, output, digest, len(direct), "direct objects, identical", file=sys.stderr)
    require(all("-g" in p.split() for obj in objects.values() for p in obj["producers"]),
            "missing -g in producer")
    return dict(cpv=cpv, effective=effective, linker="ref-bfd", linker_sha256=gate.LINKER,
                base_tar_sha256=plan["base_sha256"], exact_binaries=len(plan["base"]) + len(plan["binaries"]),
                revision=plan["revision"], pilot=plan["pilot"], tree=plan["tree"],
                source_revision=plan["recipe"]["revision"], source=plan["recipe"]["archives"][0],
                rebuilt_helpers=rebuilt, helper_sources=plan.get("helper_sources", {}),
                objects=objects, links=links, excluded=excluded)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as scratch:
        report = verify(Path("/capture"), json.loads(Path("/plan.json").read_bytes()), Path(scratch))
    print(json.dumps(report, indent=2, sort_keys=True))
