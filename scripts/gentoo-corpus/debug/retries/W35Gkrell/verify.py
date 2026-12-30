"""Verify the raw debug capture and relink in an empty root in the clean Docker guest."""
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
from tempfile import TemporaryDirectory
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_capture as gate
import replay

require = gate.require
BFD = Path(replay.REFERENCE["ref-bfd"][0])
PLUGIN = Path("/usr/libexec/gcc/x86_64-pc-linux-gnu/16/liblto_plugin.so")
EXPECTED = {
    "gkrellmbluez.so": ("gkrellm-bluez-alert", "gkrellm-bluez-linux", "gkrellm-bluez-preferences",
                        "gkrellm-bluez-chart", "gkrellm-bluez-monitor", "gkrellm-bluez"),
    "gkrellmss.so": ("gkrellmss", "oscope", "spectrum", "sdlib", "option"),
}


def read(root, name):
    return gate.regular(root, name).read_text().strip()


def metadata(root, plan, cpv):
    target = plan["targets"][cpv]
    require(read(root, "status") == "0" and int(read(root, "build.ns")) > 0, "failed compile")
    effective = json.loads(read(root, "effective.json"))
    archive = plan["archives"][cpv]
    require({s.strip() for s in read(root, "archives").splitlines()} == {archive["file"]}
            and effective["A"] == archive["file"]
            and read(root, "archive.sha256") == archive["sha256"], "archive mismatch")
    cflags = gate.DEFAULT
    if target["output"] in ("gkrellshoot.so", "gkrellmbluez.so"):
        cflags += " -std=gnu17"
    require(effective["CFLAGS"] == cflags and effective["CXXFLAGS"] == gate.DEFAULT
            and effective["LDFLAGS"] == gate.LDFLAGS, "unexpected flags")
    require(sorted(effective["USE"].split()) == sorted(target["use"].split()), "wrong target USE")
    installed = json.loads(read(root, "records/installed.json"))
    require(installed["target"] == cpv, "wrong target")
    packages = {p["cpv"]: p for p in installed["packages"]}
    require(len(packages) == len(installed["packages"]), "duplicate installed package")
    selected = {*plan["base"], *plan["support"], *plan["common"], *target["extra"]}
    require(packages.keys() == selected, "unexpected installed package set")
    for name, actual in packages.items():
        binary = plan["binaries"].get(name) or plan["base"].get(name)
        expected = binary or plan["support"][name]
        require(actual["SLOT"] == expected["SLOT"] and
                sorted(actual["USE"].split()) == sorted(expected["USE"].split()), f"wrong variant {name}")
        if binary:
            md5 = binary.get("md5", binary["BINPKGMD5"])
            require((actual.get("BINPKGMD5") or "") == md5 and
                    (actual.get("BUILD_TIME") or "") == binary["BUILD_TIME"], f"wrong binary {name}")
    require(effective["CHOST"] == "x86_64-pc-linux-gnu" and effective["LICENSE"] == "GPL-2"
            and not effective["RESTRICT"].strip(), "unexpected target metadata")
    require(not any(c.startswith("dev-util/itstool-") for c in packages), "unexpected itstool")
    return effective


def check_direct(output, direct, objects):
    names = EXPECTED.get(output, (Path(output).stem,))
    prefix = ".libs/gkrellmbluez_la-" if output == "gkrellmbluez.so" else ""
    expected = sorted(prefix + n + ".o" for n in names)
    actual = sorted(i["path"] for i in direct)
    require(expected == actual, f"expected {expected}, got {actual}")
    producers = []
    for obj in direct:
        values = objects[obj["sha256"]]["producers"]
        require(len(values) == 1, "expected one unit per object")
        words = values[0].split()
        require("-g" in words and [w for w in words if w.startswith("-O")][-1:] == ["-O0"],
                "expected -g and final -O0")
        if output in ("gkrellmbluez.so", "gkrellmss.so", "gkrellshoot.so"):
            require("-std=gnu17" in words, "expected GNU17")
        producers.extend(values)
    return producers


def check_plugin(path, output, producers):
    with path.open("rb") as stream:
        header = stream.read(20)
    require(header.startswith(b"\x7fELF\x02\x01") and header[16:] == b"\x03\0>\0",
            "not an x86-64 shared object")
    symbols = subprocess.check_output(["readelf", "-W", "--dyn-syms", path], text=True)
    require(re.search(r"FUNC\s+GLOBAL\s+DEFAULT\s+\d+\s+gkrellm_init_plugin$", symbols, re.M),
            "missing plugin entry point")
    if output == "gkrellmss.so":
        dynamic = subprocess.check_output(["readelf", "-Wd", path], text=True)
        for lib in ("libasound.so.2", "libfftw3.so.3"):
            require(any("(NEEDED)" in line and f"[{lib}]" in line for line in dynamic.splitlines()),
                    f"missing {lib}")
    _, linked = gate.dwarf(path)
    require(Counter(linked) == Counter(producers), "plugin compilation unit mismatch")


def check_providers(root, plan, cpv, record, direct):
    """Check link inputs against the clean pilot base or the exact binary payload."""
    owners = json.loads(read(root, "records/installed.json"))["input_owners"]
    allowed = set(plan["common"] + plan["targets"][cpv]["extra"])
    pending = {}
    target = {d["path"] for d in direct}
    for item in record["inputs"]:
        path = item.get("real", item["path"])
        if item["path"] in target:
            continue
        if path in ("/etc/ld.so.conf", "/etc/ld.so.conf.d/05gcc-x86_64-pc-linux-gnu.conf"):
            require(replay.sha256(path) == item["sha256"], f"wrong base input {path}")
            continue
        owner = owners.get(path) or owners.get(item["path"])
        require(path.startswith("/usr/") and owner, f"unknown input {path}")
        if owner in ("sys-devel/gcc-16.2.1_p20260926", "sys-libs/glibc-2.43-r7"):
            require(replay.sha256(path) == item["sha256"], f"wrong base input {path}")
        else:
            require(owner in allowed, f"unexpected dependency {owner}")
            pending.setdefault(owner, {})["image" + path] = item["sha256"]
    for owner, expected in pending.items():
        gpkg = Path("/verify/binpkgs", owner + ".gpkg.tar")
        require(replay.sha256(gpkg) == plan["binaries"][owner]["sha256"], owner)
        with tarfile.open(gpkg) as outer:
            image, = [m for m in outer if m.name.endswith(("/image.tar.xz", "/image.tar.zst"))]
            with tarfile.open(fileobj=outer.extractfile(image), mode="r|*") as payload:
                for member in payload:
                    if member.name in expected:
                        require(member.isreg() and hashlib.sha256(payload.extractfile(member).read()).hexdigest()
                                == expected.pop(member.name), f"wrong payload {member.name}")
        require(not expected, f"missing payload in {owner}")
    return sorted(pending)


def link(record, store, root):
    """Use the pilot BFD and its loader, with no build tree or system search fallback."""
    require(replay.sha256(BFD) == gate.LINKER, "wrong reference linker")
    links = replay.base_root_links(Path("/"))
    require(record.get("root_symlinks", links) == links, "wrong root symlinks")
    root.mkdir()
    problems = replay.restore(record, store, root, links)
    require(not problems, str(problems))
    cwd = root / record["cwd"].lstrip("/")
    out = cwd / record["output"]
    require(not os.path.lexists(out) and out.resolve().is_relative_to(root), "nonempty output")
    args = record["args"]
    require(not record["response_files"] and args[:2] == ["-plugin", str(PLUGIN)]
            and not any(re.match(r"^-{1,2}plugin(?:$|=)|^@", a) for a in args[2:])
            and replay.sha256(root / PLUGIN.relative_to("/")) == replay.sha256(PLUGIN),
            "unexpected GCC linker plugin")
    tools = root / "tools"
    tools.mkdir()
    shutil.copy(BFD, tools / "ld.bfd")
    # Resolve only the trusted linker's runtime. Never use ldd on the package.
    deps = subprocess.check_output(["ldd", BFD], text=True)
    for library in re.findall(r"(/\S+) \(", deps):
        shutil.copy(library, tools / Path(library).name)
    (root / "tmp").mkdir(exist_ok=True)
    (root / "tmp").chmod(0o1777)
    out.parent.chmod(0o1777)

    def enter():
        os.chroot(root)
        os.chdir(record["cwd"])
        os.setgroups([])
        os.setgid(65534)
        os.setuid(65534)

    env = {k: v for k, v in record["env"].items() if k in replay.LINKER_ENV}
    cmd = ["/tools/ld-linux-x86-64.so.2", "--inhibit-cache", "--library-path",
           "/tools", "/tools/ld.bfd", *record["args"]]
    subprocess.run(cmd, preexec_fn=enter, env=dict(env, LC_ALL="C"), timeout=120, check=True,
                   stdout=subprocess.DEVNULL)
    return out


def verify(root, plan, cpv):
    effective = metadata(root, plan, cpv)
    output = plan["targets"][cpv]["output"]
    records = root / "records/links-bfd"
    candidates, excluded = [], []
    for file in sorted(records.glob("*.json")):
        record = json.loads(read(records, file.name))
        reason = gate.classify(record, cpv)
        if reason == "configure probe":
            excluded.append(dict(record=file.name, reason=reason, exit=record["exit"]))
        else:
            require(reason is None, f"{reason} in {file.name}")
            candidates.append((file, record))
    require(len(candidates) == 1, "expected exactly one plugin link")
    file, record = candidates[0]
    capture = replay.sha256(file)
    require(plan["linker_sha256"] == gate.LINKER, "wrong pilot BFD")
    require(record["output_kind"] == "dyn" and record["output"] in (output, ".libs/" + output)
            and record["env"]["EBUILD_PHASE"] == "compile", "unexpected plugin link")
    original = gate.regular(root, "reference.so")
    digest = replay.sha256(original)
    require(digest == record["output_sha256"] and original.stat().st_size == record["output_size"],
            "original plugin mismatch")
    with TemporaryDirectory() as tmp:
        args = SimpleNamespace(store=root / "store", scratch=Path(tmp))
        objects = {}
        direct = gate.inspect_inputs(replay, args, record, {}, objects)
        producers = check_direct(output, direct, objects)
        check_plugin(original, output, producers)
        providers = check_providers(root, plan, cpv, record, direct)
        actual = link(record, args.store, args.scratch / "root")
        require(actual.read_bytes() == original.read_bytes(), "GNU BFD output differs")
        require(capture == replay.sha256(file), "capture record changed")
        return dict(cpv=cpv, ok=True, effective=effective, archive_sha256=plan["archives"][cpv]["sha256"],
                    output=output, size=actual.stat().st_size, record=file.name,
                    capture_sha256=capture, case_id=gate.case_id(record),
                    base_tar_sha256=plan["base_tar_sha256"], linker="ref-bfd",
                    direct_objects=direct, objects=objects, excluded=excluded,
                    inputs=len(record["inputs"]), binary_providers=providers,
                    omitted_dependencies=len(plan["targets"][cpv]["omitted"]),
                    linker_sha256=gate.LINKER, reference=digest, output_sha256=replay.sha256(actual),
                    status="identical", reference_exit=record["exit"], exit=0)


def unpack_capture(stream, root):
    # Only regular files and directories. Never follow a link into another case.
    with tarfile.open(fileobj=stream, mode="r|") as archive:
        for m in archive:
            path = Path(m.name)
            require(not path.is_absolute() and ".." not in path.parts, "unsafe capture path")
            dest = root / path
            if m.isdir():
                dest.mkdir(parents=True, exist_ok=True)
            else:
                require(m.isreg(), "unexpected archive member")
                dest.parent.mkdir(parents=True, exist_ok=True)
                with dest.open("xb") as f:
                    shutil.copyfileobj(archive.extractfile(m), f)


if __name__ == "__main__":
    plan = json.loads(Path("/verify/inputs.json").read_bytes())
    with TemporaryDirectory() as capture:
        unpack_capture(sys.stdin.buffer, Path(capture))
        print(json.dumps(verify(Path(capture), plan, sys.argv[1]), indent=2, sort_keys=True))
