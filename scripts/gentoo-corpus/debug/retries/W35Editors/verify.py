"""Check a completed capture and replay each non-probe in an empty guest chroot."""

from collections import Counter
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
from check_capture import require
import replay

BFD = Path(replay.REFERENCE["ref-bfd"][0])
LOADER = Path("/lib64/ld-linux-x86-64.so.2")
GCC_PLUGIN = "/usr/libexec/gcc/x86_64-pc-linux-gnu/16/liblto_plugin.so"
SUPPORT = {"dev-python/cython-3.3.1", "dev-python/lxml-6.1.3"}
HELPERS = {"Gedit-3.0", "test-tagged-entry", "test-tagged-entry-2"}


def verify_metadata(root, plan):
    cpv = plan["cpv"]
    fields = dict(CFLAGS=gate.DEFAULT, CXXFLAGS=gate.DEFAULT, LDFLAGS=gate.LDFLAGS)
    if cpv == "app-editors/gedit-49.0-r1":
        # vala_setup adds this C-only flag, also present in the release row.
        fields["CFLAGS"] += " -Wno-incompatible-pointer-types"
    require(gate.regular(root, "status").read_text().strip() == "0", "build failed")
    env = json.loads(gate.regular(root, "effective.json").read_bytes())
    for field, expected in fields.items():
        require(env[field].split() == expected.split(), f"unexpected {field}")
    observations = gate.regular(root, "archives").read_text().splitlines()
    archives = env["A"].split()
    require(observations and all(line.split() == archives for line in observations)
            and sorted(archives) == sorted(plan["archives"]), "compile-phase A mismatch")
    require(env["CHOST"] == "x86_64-pc-linux-gnu" and not env["RESTRICT"]
            and env["LICENSE"].split() == plan["license"].split(), "unexpected target metadata")
    require(sorted(env["USE"].split()) == sorted(plan["use"].split()), "target USE mismatch")
    snapshot = json.loads(gate.regular(root, "records/installed.json").read_bytes())
    require(snapshot["target"] == cpv, "capture target mismatch")
    rows = snapshot["packages"]
    actual = {row["cpv"]: row for row in rows}
    require(len(actual) == len(rows) and cpv not in actual, "unexpected installed target or duplicate")
    wanted = set(plan["base"]) | plan["binaries"].keys() | SUPPORT
    require(actual.keys() == wanted, f"missing or extra dependencies: {actual.keys() ^ wanted}")
    for name, row in actual.items():
        expected = plan["installed"][name]
        require(row["SLOT"] == expected["SLOT"]
                and sorted(row["USE"].split()) == sorted(expected["USE"].split()),
                f"wrong SLOT or USE for {name}")
        if name in SUPPORT:
            require(row["CFLAGS"] == row["CXXFLAGS"] == "-O2 -pipe"
                    and row["CHOST"] == env["CHOST"] and row["LDFLAGS"] == gate.LDFLAGS,
                    f"wrong tool flags for {name}")
        else:
            for field in ("BINPKGMD5", "BUILD_TIME"):
                require(row.get(field, "") == expected.get(field, ""), f"wrong {field} for {name}")
    return {k: env[k] for k in ("A", "USE", "CHOST", "RESTRICT", "LICENSE", *fields)}


def tool_files():
    require(replay.sha256(BFD) == gate.LINKER, "wrong GNU ld.bfd")
    listing = subprocess.check_output([LOADER, "--list", BFD], text=True)
    libs = re.findall(r"(/\S+) \(0x[\da-f]+\)", listing)
    require(str(LOADER) in libs, "missing reference loader")
    return [BFD, *map(Path, libs)]


def relink(root, store, record, tools):
    # gate.inspect_inputs has checked paths, digests and sizes. No implicit
    # build tree, system libraries or earlier replay output is available here.
    cwd = Path(record["cwd"])
    out = cwd / record["output"]
    require(out.is_relative_to(cwd) and ".." not in out.parts, "unexpected output path")
    links = replay.base_root_links(Path("/"))
    require(record.get("root_symlinks", links) == links, "wrong root links")
    require(not record.get("response_files"), "unexpected response file")
    problems = replay.restore(record, store, root, links)
    require(not problems, f"restore failure: {problems[:3]}")
    args = record["args"]
    require(args[:2] == ["-plugin", GCC_PLUGIN] and not any(
        a.split("=", 1)[0] in ("--plugin", "-plugin") for a in args[2:]), "unexpected plugin")
    require(replay.sha256(root / GCC_PLUGIN[1:]) == replay.sha256(Path(GCC_PLUGIN)), "wrong plugin")
    bundle = root / "corpus-tool"
    bundle.mkdir()
    for tool in tools:
        shutil.copy2(tool, bundle / tool.name)
    output = root / out.relative_to("/")
    require(not output.exists() and not output.is_symlink(), "output already present")
    output.parent.chmod(0o777)
    root.chmod(0o755)

    def enter():
        os.chroot(root)
        os.chdir(cwd)
        os.setgroups([])
        os.setgid(65534)
        os.setuid(65534)

    env = {k: v for k, v in record.get("env", {}).items() if k in replay.LINKER_ENV}
    cmd = ["/corpus-tool/" + LOADER.name, "--library-path", "/corpus-tool",
           "--argv0", str(BFD), "/corpus-tool/ld.bfd", *args]
    result = subprocess.run(cmd, env=dict(env, LC_ALL="C"), preexec_fn=enter, timeout=120,
                            capture_output=True)
    require(result.returncode == 0, f"BFD exit {result.returncode}: {result.stderr[:500]!r}")
    require(output.is_file() and output.stat().st_size == record["output_size"], "wrong output size")
    digest = replay.sha256(output)
    with output.open("rb") as stream:
        header = stream.read(20)
    kind = {"exec": 2, "dyn": 3}[record["output_kind"]]
    require(header[:6] == b"\x7fELF\x02\x01" and header[16:20] == bytes([kind, 0, 62, 0]),
            "wrong replay ELF kind or architecture")
    info_size, producers = gate.dwarf(output)
    require(all("-g" in p.split() for p in producers), "missing -g in linked ELF")
    return digest, info_size, len(producers)


def inspect(record, args, cache, objects):
    # Include the two libgd thin archive members in the producer gate as
    # well as the direct arguments. Never change the actual replay command.
    members = [i["path"] for i in record["inputs"] if i["path"].endswith((".o", ".lo", ".os", ".obj"))]
    check = dict(record, args=record["args"] + members)
    entries = gate.inspect_inputs(replay, args, check, cache, objects)
    for entry in entries:
        for producer in objects[entry["sha256"]]["producers"]:
            require("-g" in producer.split(), "missing -g")
    return entries


def reference_inputs(plan, record):
    name = Path(record["output"]).name
    link = plan["links"][name]
    # The scanner chooses a new temporary directory on each build.
    def normalize(path):
        if name == "Gedit-3.0":
            return re.sub(r"/tmp-introspect[\w-]+/", "/tmp-introspect/", path)
        return path

    require(normalize(record["output"]) == normalize(link["output"]), "different output path")
    found = {i.get("real") or os.path.normpath(i["path"]): i["sha256"] for i in record["inputs"]}
    for path, digest in link["system"].items():
        require(found.get(path) == digest, f"missing or changed release input {path}")
    return link


def coverage(plan, evidence):
    expected = Counter(plan["outputs"])
    if plan["cpv"] == "app-editors/gedit-49.0-r1":
        expected.update(HELPERS)
    names = Counter(Path(row["output"]).name for row in evidence.values())
    require(names == expected and names, f"unexpected output set: {names}")


def validate(capture, plan, scratch, report):
    cpv = plan["cpv"]
    report["effective"] = verify_metadata(capture, plan)
    report["archive_sha256"] = plan["archives"]
    tools = tool_files()
    cache = {}
    args = SimpleNamespace(store=capture / "store", scratch=scratch)
    links = capture / "records/links-bfd"
    require(links.is_dir() and links.resolve() == links, "unsafe record directory")
    for path in sorted(links.glob("*.json")):
        report["record"] = path.name
        record = json.loads(gate.regular(links, path.name).read_bytes())
        reason = gate.classify(record, cpv)
        if reason == "configure probe":
            report["excluded"].append(dict(record=path.name, reason=reason, exit=record["exit"],
                                           output=record["output"], expected_failure=record["exit"] != 0))
            continue
        require(reason is None, f"unexpected {reason}")
        key = gate.case_id(record)
        require(key not in report["evidence"], "duplicate record")
        reference = reference_inputs(plan, record)
        objects = inspect(record, args, cache, report["objects"])
        with tempfile.TemporaryDirectory(dir=scratch) as tmp:
            digest, size, units = relink(Path(tmp), args.store, record, tools)
        identical = digest == record["output_sha256"]
        report["evidence"][key] = dict(
            record=path.name, capture_sha256=replay.sha256(path), output=record["output"],
            release_role=reference["role"], matched_inputs=len(reference["system"]),
            reference=record["output_sha256"], actual=digest, size=record["output_size"],
            identical=identical, status="identical" if identical else "differs", exit=0,
            debug_info_bytes=size, compile_units=units, objects=objects)
        require(identical, "different GNU BFD output")
    coverage(plan, report["evidence"])
    del report["record"]
    report["ok"] = True


def main():
    plan = json.loads(Path("/verify/plan.json").read_bytes())
    report = dict(cpv=plan["cpv"], ok=False, linker_sha256=gate.LINKER, excluded=[], evidence={}, objects={})
    try:
        with tempfile.TemporaryDirectory(dir="/") as tmp:
            validate(Path("/capture"), plan, Path(tmp), report)
    except (Exception, SystemExit) as exc:
        report["error"] = f"{type(exc).__name__}: {exc}"
        print(report.get("record", plan["cpv"]), report["error"], file=sys.stderr)
    print(json.dumps(report, sort_keys=True))
    print(plan["cpv"], "PASS" if report["ok"] else "FAIL",
          sum(row["identical"] for row in report["evidence"].values()), "identical,",
          len(report["objects"]), "debug objects,",
          len(report["excluded"]), "probes", file=sys.stderr)
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
