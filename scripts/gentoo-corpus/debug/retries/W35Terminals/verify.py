"""Save original outputs in the builder, verify and replay in a clean Gentoo guest."""

from collections import Counter
import filecmp
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from types import SimpleNamespace

import check_capture as gate
import replay
from check_capture import require

BFD = Path(replay.REFERENCE["ref-bfd"][0])
PLUGIN = Path("/usr/libexec/gcc/x86_64-pc-linux-gnu/16/liblto_plugin.so")
FLAGS = dict(CFLAGS=gate.DEFAULT, CXXFLAGS=gate.DEFAULT, LDFLAGS=gate.LDFLAGS)


def installed_variants(packages, plan, base):
    installed = {row["cpv"]: row for row in packages}
    tools = plan["source_tools"]
    require(len(installed) == len(packages) and plan["cpv"] not in installed
            and installed.keys() == base | plan["providers"].keys() | tools.keys(),
            "wrong installed set")
    for name, row in installed.items():
        expected = plan["snapshot"][name]
        require(row["USE"] == expected["USE"] and row["SLOT"] == expected["SLOT"],
                f"wrong USE or SLOT for {name}")
        if name in tools:
            require(not row.get("BINPKGMD5") and row["CFLAGS"] == row["CXXFLAGS"] == "-O2 -pipe",
                    f"wrong source tool: {name}")
        else:
            require(all(row.get(k) == expected[k] for k in ("BUILD_TIME", "BINPKGMD5")),
                    f"installed binary mismatch: {name}")


def metadata(root, plan):
    cpv = plan["cpv"]
    gate.metadata(root, cpv, FLAGS)
    effective = json.loads(gate.regular(root, "effective.json").read_bytes())
    archives = [item["file"] for item in plan["recipe"]["archives"]]
    require(len(archives) == 1 and effective["A"].split() == archives
            and gate.regular(root, "archives").read_text().split() == archives,
            "compile archive mismatch")
    digest = gate.regular(root, "archive.sha256").read_text().strip()
    require(digest == plan["recipe"]["archives"][0]["sha256"], "distfile digest mismatch")
    require(effective["CHOST"] == "x86_64-pc-linux-gnu", "wrong host")
    for key in ("license", "restrict", "ldflags"):
        require(effective[key.upper()] == plan[key], f"release {key} mismatch")
    require(sorted(effective["USE"].split()) == sorted(plan["use"].split()), "target USE mismatch")
    data = json.loads(gate.regular(root, "records/installed.json").read_bytes())
    base = {p.parent.parent.name + "/" + p.parent.name for p in Path("/var/db/pkg").glob("*/*/USE")}
    require(len(base) == 304, "wrong reference base")
    installed_variants(data["packages"], plan, base)
    return effective


def records(root, plan):
    cpv = plan["cpv"]
    shipped = {Path(p).name for p in plan["shipped"]}
    expected = set(shipped)
    if cpv == "x11-terms/gnome-terminal-3.58.0":
        expected.update(("test-regex", "test-default"))
    selected, excluded = {}, []
    for path in sorted((root / "records/links-bfd").glob("*.json")):
        record = json.loads(gate.regular(root, path.relative_to(root)).read_bytes())
        reason = gate.classify(record, cpv)
        if reason == "configure probe":
            excluded.append(dict(record=path.name, reason=reason, exit=record["exit"]))
            continue
        output = Path(record["output"])
        require(not output.is_absolute() and ".." not in output.parts, "unsafe output")
        name = output.name
        require(reason is None and record["env"].get("EBUILD_PHASE") == "compile",
                f"not a successful compile link: {name} ({reason})")
        require(name in expected and name not in selected, f"unexpected or duplicate link: {name}")
        selected[name] = (path.name, record, name in shipped)
    require(shipped and selected.keys() == expected,
            f"missing links: {sorted(expected - selected.keys())}")
    return selected, excluded


def save(root, plan):
    # Keep a non-executable copy of every linked file. Neither phase runs these.
    archive, = plan["recipe"]["archives"]
    dist = Path("/var/cache/distfiles")
    for item in [archive, *plan["source_tools"].values()]:
        require(replay.sha256(dist / item["file"]) == item["sha256"], "wrong distfile in guest")
    (root / "archive.sha256").write_text(archive["sha256"] + "\n")
    final = root / "finals"
    final.mkdir()
    work = Path("/var/tmp/portage") / plan["cpv"] / "work"
    for name, (_, record, _) in records(root, plan)[0].items():
        out = Path(record["cwd"], record["output"]).resolve(strict=True)
        require(out.is_relative_to(work) and out.is_file()
                and replay.sha256(out) == record["output_sha256"], f"wrong build output: {name}")
        shutil.copyfile(out, final / name)


def bundle(dest):
    # Only the trusted base's linker is passed to ldd.
    require(replay.sha256(BFD) == gate.LINKER, "wrong reference GNU ld")
    dest.mkdir()
    shutil.copy2(BFD, dest / "ld.bfd")
    libs = subprocess.check_output(["ldd", BFD], text=True)
    for path in re.findall(r"(?:^|\s)(/\S+)", libs):
        shutil.copy2(path, dest / Path(path).name)
    require((dest / "ld-linux-x86-64.so.2").is_file(), "missing loader")


def relink(root, record, store, original):
    """Use the repository's restoration with an empty chroot, entirely inside Docker."""
    require(not record.get("response_files"), "unexpected response file")
    links = replay.base_root_links(Path("/"))
    require(record.get("root_symlinks", links) == links, "wrong root links")
    problems = replay.restore(record, store, root, links)
    require(not problems, str(problems))
    require(not replay.has_gcc_lto_ir(record, root), "unexpected LTO")
    out = root / Path(record["cwd"], record["output"]).relative_to("/")
    require(out.resolve() == out and not out.exists(), "unsafe or preexisting output")
    args = record["args"]
    require([a for a in args if a.startswith(("-plugin", "--plugin"))
             and not a.startswith("-plugin-opt=")] == ["-plugin"]
            and replay.gcc_lto_plugin(args) == str(PLUGIN)
            and replay.sha256(root / PLUGIN.relative_to("/")) == replay.sha256(PLUGIN),
            "unexpected linker plugin")
    bundle(root / "ref")
    # CMake also requests a dependency file. Grant the linker only scratch writes.
    for arg in args:
        if arg.startswith("--dependency-file="):
            dep = root / Path(record["cwd"], arg.split("=", 1)[1]).relative_to("/")
            require(dep.resolve() == dep and not dep.exists(), "bad dependency file")
            dep.parent.chmod(0o1777)
    root.chmod(0o755)
    out.parent.chmod(0o1777)

    def isolate():
        os.chroot(root)
        os.chdir(record["cwd"])
        os.setgroups([])
        os.setgid(65534)
        os.setuid(65534)

    env = {k: v for k, v in record["env"].items() if k in replay.LINKER_ENV}
    proc = subprocess.run(["/ref/ld-linux-x86-64.so.2", "--inhibit-cache", "--library-path",
                           "/ref", "/ref/ld.bfd", *args], preexec_fn=isolate,
                          env=dict(env, LC_ALL="C"), stdin=subprocess.DEVNULL,
                          capture_output=True, timeout=120)
    require(proc.returncode == 0, f"ld.bfd failed: {proc.stderr[:1200]!r}")
    digest = replay.sha256(out)
    require(digest == record["output_sha256"] and out.stat().st_size == record["output_size"]
            and filecmp.cmp(out, original, shallow=False), "GNU BFD output differs")
    return digest


def units(path):
    """Match each DWARF compilation unit by compiler, file and build directory."""
    proc = subprocess.run(["readelf", "-wi", "-wN", path], capture_output=True,
                          check=True, timeout=60)
    blocks = proc.stdout.decode(errors="replace").split("(DW_TAG_compile_unit)")[1:]
    require(blocks and not proc.stderr, f"bad DWARF in {path}")
    result = Counter()
    for block in blocks:
        fields = re.findall(r"DW_AT_(producer|name|comp_dir)\s*:\s*(?:\([^\n]*?\):?\s*)*([^\n]+)",
                            block.split("\n <1>", 1)[0])
        attrs = dict(fields)
        require(len(fields) == len(attrs) == 3, f"ambiguous DWARF unit in {path}")
        result[attrs["producer"], attrs["name"], attrs["comp_dir"]] += 1
    return result


def archive_members(path, linked):
    """The two MATE archives have one package compilation unit per member."""
    members, compiled = {}, Counter()
    names = subprocess.check_output(["ar", "t", path], text=True).splitlines()
    require(names and len(names) == len(set(names)), "empty or ambiguous archive")
    for name in names:
        require(re.fullmatch(r"[\w+.-]+\.o", name), "unexpected archive member")
        # ar p avoids extracting a path given by the archive.
        obj = path.parent / "member.o"
        obj.write_bytes(subprocess.check_output(["ar", "p", path, name]))
        size, producers = gate.dwarf(obj)
        unit, = units(obj).elements()
        compiled[unit] += 1
        members[name] = dict(sha256=replay.sha256(obj), debug_info_bytes=size,
                             producers=producers, linked=unit in linked)
    return members, compiled


def check_units(original, record, direct, scratch):
    """All package units must be debug. One server CU comes from the base C library."""
    linked = units(original)
    package = Counter()
    for obj in direct:
        package.update(units(scratch / obj["sha256"]))
    archives, members = {}, Counter()
    for item in record["inputs"]:
        path = item["path"]
        if path.startswith(("/usr/", "/lib/", "/lib64/")) or not path.endswith(".a"):
            continue
        obj = scratch / item["sha256"]
        details, compiled = archive_members(obj, linked)
        members.update(compiled)
        archives[path] = dict(sha256=item["sha256"], members=details)
    system = []
    if original.name == "gnome-terminal-server":
        libc = Path("/usr/lib64/libc_nonshared.a")
        digest = replay.sha256(libc)
        require(any(i["path"] == str(libc) and i["sha256"] == digest for i in record["inputs"]),
                "wrong libc_nonshared.a")
        atfork, = [cu for cu in units(libc) if cu[1] == "../sysdeps/pthread/pthread_atfork.c"]
        require(linked[atfork] == 1, "unexpected glibc contribution")
        del linked[atfork]
        system.append(dict(path=str(libc), sha256=digest, unit=atfork))
    require(package <= linked <= package + members, "unmatched compilation units")
    require(all("-g" in cu[0].split() for cu in package + members), "missing literal -g")
    return dict(package_units=linked.total(), local_archives=archives, system_units=system)


def verify(root, plan):
    effective = metadata(root, plan)
    chosen, excluded = records(root, plan)
    evidence, objects, cache = {}, {}, {}
    with TemporaryDirectory() as tmp:
        args = SimpleNamespace(store=root / "store", scratch=Path(tmp))
        for name, (filename, record, shipped) in chosen.items():
            original = gate.regular(root, "finals/" + name)
            require(replay.sha256(original) == record["output_sha256"], "wrong original ELF")
            direct = gate.inspect_inputs(replay, args, record, cache, objects)
            with original.open("rb") as f:
                header = f.read(20)
            kind = {"exec": 2, "dyn": 3}[record["output_kind"]]
            require(header.startswith(b"\x7fELF\2\1") and header[16:20] == bytes([kind, 0, 62, 0]),
                    "wrong original ELF kind")
            debug = check_units(original, record, direct, args.scratch)
            with TemporaryDirectory() as case:
                digest = relink(Path(case), record, args.store, original)
            evidence[name] = dict(record=filename, shipped=shipped, direct_objects=direct,
                                  case_id=gate.case_id(record), **debug,
                                  size=record["output_size"], reference=record["output_sha256"],
                                  actual=digest, exit=0, identical=True)
    return dict(cpv=plan["cpv"], configuration="debug", effective=effective,
                linker_sha256=gate.LINKER, release=plan["release"], pilot=plan["pilot"],
                source=plan["recipe"]["archives"][0],
                binary_providers=len(plan["providers"]), source_tools=sorted(plan["source_tools"]),
                evidence=evidence, objects=objects, excluded=excluded, ok=True)


if __name__ == "__main__":
    require(Path("/.dockerenv").is_file(), "run only via the Docker driver")
    root = Path("/corpus")
    if sys.argv[1:] == ["save"]:
        save(root, json.loads(Path("/seed/retry.json").read_bytes()))
    elif sys.argv[1:] == ["verify"]:
        print(json.dumps(verify(root, json.loads(Path("/retry.json").read_bytes())), indent=2))
    else:
        raise SystemExit("expected save or verify")
