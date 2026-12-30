"""Validate a private capture in a clean, network-disabled pilot container."""

from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_capture as gate
from check_capture import require
import replay


def settings(root, job, base):
    cpv = job["cpv"]
    default = gate.DEFAULT + (" -g3" if cpv == "media-gfx/gnome-screenshot-41.0-r1" else "")
    expected = dict(CXXFLAGS=default, LDFLAGS=gate.LDFLAGS)
    gate.metadata(root, cpv, expected)
    env = json.loads(gate.regular(root, "effective.json").read_bytes())
    flags = default.split()
    if cpv == "media-gfx/gthumb-3.12.12":
        flags.append("-DGENTOO_GTK_HIDE_X11")
    require(env["CFLAGS"].split() == flags, "unexpected CFLAGS")
    require(sorted(env["USE"].split()) == sorted(job["use"].split()), "target USE mismatch")
    recipe = job["recipe"]
    config, = recipe["configurations"]
    require(cpv == recipe["cpv"] == config["cpv"] and
            sorted(config["use"].split()) == sorted(env["USE"].split()), "wrong source configuration")
    archives = sorted(gate.regular(root, "archives").read_text().split())
    require(archives and archives == sorted(env["A"].split()) ==
            sorted(Path(path).name for path in config["files"]) ==
            sorted(row["file"] for row in recipe["archives"]), "compile A mismatch")

    installed = json.loads(gate.regular(root, "records/installed.json").read_bytes())["packages"]
    actual = {p["cpv"]: p for p in installed}
    required = set(job["providers"]) | set(job["support"])
    require(base.isdisjoint(required), "attempt to replace a base package")
    require(len(actual) == len(installed) and actual.keys() == base | required and cpv not in actual,
            "unexpected installed set")
    for name, pkg in actual.items():
        pin = job["snapshot"][name]
        require(sorted(pkg["USE"].split()) == sorted(pin["USE"].split()) and pkg["SLOT"] == pin["SLOT"],
                f"wrong installed variant of {name}")
        if name in job["support"]:
            require(not pkg.get("BINPKGMD5"), f"unexpected binary for source dependency {name}")
        else:
            for field in ("BINPKGMD5", "BUILD_TIME"):
                require((pkg.get(field) or "") == (pin.get(field) or ""), f"wrong {field} for {name}")
    return env


def tools(dest, digest):
    # Only run ldd on the trusted, digest-checked linker from the fresh base.
    binary = Path(replay.REFERENCE["ref-bfd"][0])
    require(replay.sha256(binary) == gate.LINKER == digest, "wrong GNU ld.bfd")
    dest.mkdir()
    shutil.copy(binary, dest / "ld.bfd")
    libs = subprocess.check_output(["ldd", binary], text=True)
    for path in re.findall(r"(?:^|\s)(/[^ ]+) \(", libs):
        shutil.copy(path, dest)
    require((dest / "ld-linux-x86-64.so.2").is_file(), "missing BFD loader")


def compare(record, path):
    require(path.is_file() and not path.is_symlink(), "missing replay output")
    with path.open("rb") as stream:
        header = stream.read(20)
    require(header.startswith(b"\x7fELF\x02\x01") and
            header[16:20] == bytes([{"exec": 2, "dyn": 3}[record["output_kind"]], 0, 62, 0]),
            "wrong output kind or machine")
    actual = replay.sha256(path)
    require(actual == record["output_sha256"] and path.stat().st_size == record["output_size"],
            f"GNU BFD replay differs for {record['output']}: expected {record['output_sha256']}, got {actual}")
    sections = subprocess.check_output(["readelf", "-SW", path], text=True)
    require(re.search(r"\]\s+\.debug_info\s+PROGBITS", sections), "no output .debug_info")
    return actual


def output_units(path, direct, inputs, objects):
    # Archive extraction can discard whole objects. Every direct unit must
    # remain, and each final producer must be accounted for by a debug input.
    proc = subprocess.run(["readelf", "-W", "-wi", "-wN", "--dwarf-depth=1", path],
                          capture_output=True, timeout=120, check=True)
    dump = proc.stdout.decode(errors="replace")
    found = Counter(re.findall(r"DW_AT_producer\s*:\s*(?:\([^\n]*?\):?\s*)*([^\n]+)", dump))
    require(found and not proc.stderr and found.total() == dump.count("(DW_TAG_compile_unit)"),
            "missing or malformed output compilation units")

    def expected(items):
        return Counter(p for item in items for p in objects[item["sha256"]]["producers"])

    require(expected(direct) <= found, f"missing direct units in {path.name}")
    unknown = found - expected(inputs)
    require(not unknown, f"unaccounted output producers in {path.name}: {unknown}")
    return found.total()


def relink(args, record, bundle, direct, inputs, objects):
    # Keep the absolute cwd, search paths and arguments. A new chroot per
    # link keeps both the build and the verifier's /usr out of the search.
    with tempfile.TemporaryDirectory(dir=args.scratch) as tmp:
        root = Path(tmp) / "root"
        root.mkdir()
        problems = replay.restore(record, args.store, root, args.root_links)
        require(not problems, f"incomplete capture: {problems[:3]}")
        output = root / record["cwd"].lstrip("/") / record["output"]
        require(root in output.resolve().parents and not os.path.lexists(output),
                "replay output already present or outside root")
        shutil.copytree(bundle, root / "bfd")
        (root / "tmp").mkdir(exist_ok=True)
        # The compiler driver supplies the GCC plugin even for non-LTO code.
        # Only the stock base plugin may be loaded.
        words = replay.record_args(record, root)
        plugin = "/usr/libexec/gcc/x86_64-pc-linux-gnu/16/liblto_plugin.so"
        require(words[:2] == ["-plugin", plugin] and
                not any(re.match(r"^--?plugin(?:=|$)", w) for w in words[2:]) and
                replay.sha256(root / plugin.lstrip("/")) == replay.sha256(Path(plugin)),
                "unexpected GCC plugin")
        os.chown(output.parent, 65534, 65534)

        def enter():
            os.chroot(root)
            os.chdir(record["cwd"])
            os.setgroups([])
            os.setgid(65534)
            os.setuid(65534)

        env = {k: v for k, v in record["env"].items() if k in replay.LINKER_ENV}
        cmd = ["/bfd/ld-linux-x86-64.so.2", "--library-path", "/bfd", "/bfd/ld.bfd", *record["args"]]
        subprocess.run(cmd, env=dict(env, LC_ALL="C"), preexec_fn=enter, timeout=120, check=True,
                       stdout=sys.stderr, stdin=subprocess.DEVNULL)
        return compare(record, output), output_units(output, direct, inputs, objects)


def inspect_local(args, record, direct, objects):
    # Cover local archive members too. The capture shim saves a thin
    # archive's external members as individual .o inputs.
    inputs = list(direct)
    seen = {d["sha256"] for d in direct}
    for item in record["inputs"]:
        name, digest = item["path"], item["sha256"]
        path = os.path.normpath(os.path.join(record["cwd"], name))
        if not path.startswith("/var/tmp/portage/") or digest in seen:
            continue
        obj = args.scratch / digest
        if name.endswith(".o"):
            size, values = gate.dwarf(obj)
            objects[digest] = dict(debug_info_bytes=size, producers=values)
            inputs.append(dict(path=name, sha256=digest))
        if not name.endswith(".a"):
            continue
        with obj.open("rb") as stream:
            magic = stream.read(8)
        if magic == b"!<thin>\n":
            from ld_capture import thin_archive_members

            # The store is content-addressed. Resolve relative to the recorded
            # archive rather than the digest's temporary directory.
            members = thin_archive_members(str(obj))
            saved = {os.path.normpath(os.path.join(record["cwd"], p["path"]))
                     for p in record["inputs"] if p["path"].endswith(".o")}
            require(members and all(os.path.normpath(os.path.join(
                os.path.dirname(path), os.path.relpath(m, obj.parent))) in saved for m in members),
                "missing thin archive members")
            continue
        require(magic == b"!<arch>\n", "invalid archive")
        members = subprocess.check_output(["ar", "t", obj], text=True).splitlines()
        require(members and len(members) == len(set(members)), "empty or ambiguous archive")
        for member in members:
            require(re.fullmatch(r"[\w.+-]+\.o", member), "invalid member name")
            data = subprocess.check_output(["ar", "p", obj, member])
            key = hashlib.sha256(data).hexdigest()
            if key not in objects:
                scratch = args.scratch / "member.o"
                scratch.write_bytes(data)
                length, values = gate.dwarf(scratch)
                objects[key] = dict(debug_info_bytes=length, producers=values)
            inputs.append(dict(path=f"{name}({member})", sha256=key))
    for item in inputs:
        for producer in objects[item["sha256"]]["producers"]:
            require("-g" in producer.split(), f"missing -g for {item['path']}")
    return inputs


def coverage(links, job):
    expected = job["shipped"] + job["tests"]
    require(job["shipped"] and len(set(expected)) == len(expected) and
            Counter(l["output"] for l in links) == Counter(expected), "missing or duplicate outputs")


def verify(root, job, scratch):
    vdb = Path("/var/db/pkg")
    base = {str(p.parent.relative_to(vdb)) for p in vdb.glob("*/*/SLOT")}
    require(len(base) == 304, "unexpected pilot base")
    env = settings(root, job, base)
    cpv = job["cpv"]
    args = SimpleNamespace(scratch=scratch, store=root / "store", root_links=replay.base_root_links(Path("/")))
    bundle = scratch / "tools"
    tools(bundle, job["linker"])
    links, excluded, cache, objects = [], [], {}, {}
    for path in sorted((root / "records/links-bfd").glob("*.json")):
        record = json.loads(gate.regular(root, path.relative_to(root)).read_bytes())
        reason = gate.classify(record, cpv)
        output = record["output"]
        if reason:
            require(reason == "configure probe", f"unexpected exclusion: {output} ({reason})")
            excluded.append(dict(record=path.name, reason=reason, output=output, exit=record["exit"]))
            continue
        print(f"Checking {cpv} {output}", file=sys.stderr, flush=True)
        require(output in job["shipped"] + job["tests"] and record["env"]["EBUILD_PHASE"] == "compile",
                "unexpected non-probe link")
        require(record.get("root_symlinks", args.root_links) == args.root_links, "unexpected root links")
        direct = gate.inspect_inputs(replay, args, record, cache, objects)
        inputs = inspect_local(args, record, direct, objects)
        actual, units = relink(args, record, bundle, direct, inputs, objects)
        links.append(dict(record=path.name, case_id=gate.case_id(record), output=output,
                          reference=record["output_sha256"], linked_units=units,
                          actual=actual, size=record["output_size"], status="identical", exit=0,
                          role="shipped" if output in job["shipped"] else "test", objects=inputs))
    coverage(links, job)
    return dict(ok=True, cpv=cpv, effective=env, linker=job["linker"], links=links,
                objects=objects, excluded=excluded, base=job["base"], revision=job["revision"],
                pilot=job["pilot"], tree=job["tree"], sources=job["recipe"]["archives"],
                binaries=len(job["providers"]), source_tools=sorted(job["support"]),
                omitted=sorted(job["snapshot"].keys() - base - job["providers"].keys()
                               - job["support"].keys() - {cpv}))


def main():
    job = json.loads(Path("/retry.json").read_bytes())
    try:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "capture"
            with tarfile.open("/capture.tar") as archive:
                for member in archive:
                    require(member.isdir() or member.isfile(), "unexpected capture tar entry")
                    archive.extract(member, root, filter="data")
            report = verify(root, job, Path(tmp))
    except Exception as exc:
        print(json.dumps(dict(ok=False, cpv=job["cpv"], error=str(exc))))
        raise
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
