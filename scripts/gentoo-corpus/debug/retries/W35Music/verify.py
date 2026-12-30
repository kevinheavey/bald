"""Validate and replay only the expected final links in a fresh, offline guest."""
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
LOADER = "ld-linux-x86-64.so.2"


def archives(recipe):
    return sorted(a["file"] for a in recipe["archives"])


def reference_packages():
    """Read the VDB from the fresh verification guest before any installs."""
    db = Path("/var/db/pkg")
    rows = {}
    for slot in db.glob("*/*/SLOT"):
        directory = slot.parent
        rows[str(directory.relative_to(db))] = {
            field: (directory / field).read_text().strip()
            for field in ("SLOT", "USE", "BINPKGMD5", "BUILD_TIME")
            if (directory / field).is_file()
        }
    require(len(rows) == 304, "unexpected reference base")
    return rows


def metadata(plan, root, base):
    cpv = plan["cpv"]
    gate.metadata(root, cpv, dict(CFLAGS=gate.DEFAULT, CXXFLAGS=gate.DEFAULT, LDFLAGS=gate.LDFLAGS))
    effective = json.loads(gate.regular(root, "effective.json").read_bytes())
    names = archives(plan["recipe"])
    logged = gate.regular(root, "archives").read_text().split()
    require(len(names) == 1 and effective["A"].split() == logged == names,
            "target compile A mismatch")
    require(set(effective["USE"].split()) == set(plan["use"].split()), "target USE mismatch")
    require(effective["CHOST"] == "x86_64-pc-linux-gnu", "wrong architecture")
    installed = json.loads(gate.regular(root, "records/installed.json").read_bytes())
    packages = {p["cpv"]: p for p in installed["packages"]}
    require(len(packages) == len(installed["packages"]), "duplicate VDB entries")
    extra = plan["binaries"] | plan["rebuild"]
    require(packages.keys() == (base.keys() | extra.keys()), "installed package set mismatch")
    for name, fields in base.items():
        require(all(packages[name].get(k) == v for k, v in fields.items()), f"base mismatch for {name}")
    for name, pin in extra.items():
        got = packages[name]
        require(got["SLOT"] == pin["SLOT"] and set(got["USE"].split()) == set(pin["USE"].split()),
                f"wrong variant for {name}")
        if name in plan["binaries"]:
            require(got["BINPKGMD5"] == pin["BINPKGMD5"] and got["BUILD_TIME"] == pin["BUILD_TIME"],
                    f"wrong binary for {name}")
        else:
            require(not got.get("BINPKGMD5") and got["CFLAGS"] == got["CXXFLAGS"] == "-O2 -pipe",
                    f"expected release source build of {name}")
            require(sorted(gate.regular(root, "dependency-A").read_text().split()) == archives(pin["recipe"]),
                    f"dependency compile A mismatch for {name}")
    return effective


def select(plan, root):
    expected = set(plan["outputs"])
    found, excluded = {}, []
    links = root / "records/links-bfd"
    require(links.resolve(strict=True) == links and links.is_dir(), "unsafe links directory")
    for file in sorted(links.glob("*.json")):
        record = json.loads(gate.regular(root, file.relative_to(root)).read_bytes())
        reason = gate.classify(record, plan["cpv"])
        name = Path(record["output"]).name
        if reason:
            require(reason == "configure probe", f"unexpected {reason}: {name}")
            excluded.append(dict(record=file.name, reason=reason, exit=record["exit"], output=record["output"]))
        else:
            require(record["env"]["EBUILD_PHASE"] == "compile", "not a compile-phase link")
            require(name in expected and name not in found, f"unexpected or duplicate output {name}")
            found[name] = file, record
    require(found and found.keys() == expected, f"missing output(s): {sorted(expected - found.keys())}")
    return found, excluded


def bundle(dest):
    """Resolve only the verified base linker, before restoring any build inputs."""
    require(replay.sha256(BFD) == gate.LINKER, "wrong GNU ld.bfd")
    dest.mkdir()
    shutil.copy(BFD, dest)
    linked = subprocess.check_output(["ldd", BFD], text=True)
    for path in re.findall(r"(/[^ ]+) \(0x", linked):
        shutil.copy(path, dest)
    require((dest / LOADER).is_file(), "missing loader")


def identical(output, reference, record):
    digest = replay.sha256(output)
    require(digest == record["output_sha256"] and output.stat().st_size == record["output_size"]
            and output.read_bytes() == reference.read_bytes(), "replayed output differs")
    return digest


def relink(record, store, tools, reference):
    """Use a separate empty root and unprivileged BFD process per link."""
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        root.chmod(0o755)
        links = replay.base_root_links(Path("/"))
        require(record.get("root_symlinks", links) == links, "root links mismatch")
        errors = replay.restore(record, store, root, links)
        require(not errors, f"cannot restore inputs: {errors[:2]}")
        # BFD loads GCC's plugin even for these non-LTO links. Never substitute
        # an untrusted executable for the plugin from the pinned toolchain.
        args = replay.record_args(record, root)
        plugin = "/usr/libexec/gcc/x86_64-pc-linux-gnu/16/liblto_plugin.so"
        require(args[:2] == ["-plugin", plugin] and not any(
            a.startswith(("-plugin", "--plugin")) and not a.startswith("-plugin-opt=") for a in args[2:]
        ), "unexpected linker plugin")
        require(replay.sha256(root / plugin[1:]) == replay.sha256(Path(plugin)), "wrong GCC plugin")
        shutil.copytree(tools, root / "bfd")
        cwd = root / record["cwd"].lstrip("/")
        output = Path(os.path.normpath(os.path.join(record["cwd"], record["output"])))
        target = root / output.relative_to("/")
        require(target.resolve() == target and target.is_relative_to(cwd) and not target.exists(),
                "unexpected output location")
        os.chown(target.parent, 65534, 65534)
        # QSampler asks BFD to write a CMake dependency file as well as the ELF.
        for arg in record["args"]:
            if arg.startswith("--dependency-file="):
                depfile = cwd / arg.split("=", 1)[1]
                require(depfile.resolve() == depfile and depfile.is_relative_to(cwd)
                        and not depfile.exists(), "unexpected dependency file location")
                os.chown(depfile.parent, 65534, 65534)
        (root / "tmp").mkdir(exist_ok=True)
        (root / "tmp").chmod(0o1777)

        def enter():
            os.chroot(root)
            os.chdir(record["cwd"])
            os.setgroups([])
            os.setgid(65534)
            os.setuid(65534)

        env = {key: val for key, val in record["env"].items() if key in replay.LINKER_ENV}
        cmd = ["/bfd/" + LOADER, "--inhibit-cache", "--library-path", "/bfd", "/bfd/ld.bfd",
               *replay.linker_args(record, root)]
        proc = subprocess.run(cmd, preexec_fn=enter, env=dict(env, LC_ALL="C"),
                              capture_output=True, timeout=120)
        require(proc.returncode == 0, f"GNU BFD exit {proc.returncode}: {proc.stderr[:1000]!r}")
        return identical(gate.regular(root, target.relative_to(root)), reference, record)


def verify(plan, root):
    effective = metadata(plan, root, reference_packages())
    found, excluded = select(plan, root)
    links, cache, objects = [], {}, {}
    with tempfile.TemporaryDirectory() as tmp:
        args = SimpleNamespace(store=root / "store", scratch=Path(tmp))
        tools = args.scratch / "tools"
        bundle(tools)
        for name, (file, record) in sorted(found.items()):
            digest = replay.sha256(file)
            reference = gate.regular(root, "final/" + name)
            require(replay.sha256(reference) == record["output_sha256"], f"wrong final ELF {name}")
            direct = gate.inspect_inputs(replay, args, record, cache, objects)
            units = [p for d in direct for p in objects[d["sha256"]]["producers"]]
            require(all("-g" in p.split() for p in units), "missing literal -g producer")
            with reference.open("rb") as f:
                header = f.read(20)
            kind = {"exec": 2, "dyn": 3}[record["output_kind"]]
            require(header.startswith(b"\x7fELF\x02\x01") and header[16:20] == bytes([kind, 0, 62, 0]),
                    "wrong x86-64 ELF kind")
            size, producers = gate.dwarf(reference)
            require(Counter(units) == Counter(producers), f"{name} producer mismatch")
            actual = relink(record, args.store, tools, reference)
            require(digest == replay.sha256(file), "record changed during replay")
            links.append(dict(record=file.name, capture_sha256=digest, case_id=gate.case_id(record),
                              reference_exit=0, exit=0, status="identical", output=name,
                              reference_sha256=record["output_sha256"], output_sha256=actual,
                              output_size=record["output_size"], direct_objects=direct,
                              units=len(units), debug_info_bytes=size))
    require(len({link["case_id"] for link in links}) == len(links), "duplicate case ID")
    return dict(cpv=plan["cpv"], effective=effective, base_tar_sha256=plan["base"],
                linker_sha256=gate.LINKER, binaries=len(plan["binaries"]), rebuilt=list(plan["rebuild"]),
                links=links, objects=objects, excluded=excluded)


if __name__ == "__main__":
    result = verify(json.loads(Path("/plan.json").read_bytes()), Path("/capture"))
    print(json.dumps(result, sort_keys=True, indent=2))
