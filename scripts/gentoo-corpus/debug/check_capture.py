#!/usr/bin/env python3
"""Gate one completed Gentoo debug capture. See check_capture.md."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
from types import SimpleNamespace

LINKER = "fde108f718d71b7e472a8bb78a5d0053cbd8c049c03cc3b82d734c747f48ffbf"
DEFAULT = "-O0 -g -pipe"
LDFLAGS = "-Wl,-O1 -Wl,--as-needed -Wl,-z,pack-relative-relocs"
# Keep the public build-dataset.py conventions without requiring PyArrow.
PROBE = re.compile(r"(?:conftest\d*|cmTC_[\da-fA-F]+|sanitycheck[a-z]*|a\.out|"
                   r"_configtest|testfile|try_.*|mesontest.*)(?:\.exe|\.so)?")
PROBE_DIRS = ("/CMakeFiles/CMakeScratch/", "/CMakeFiles/CMakeTmp/", "/meson-private/",
              "/conftest.dir/", "/.conf_check_", "/config-tests/")


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def case_id(r):
    def canonical(s):
        return re.sub(r"(?<=/)cc[A-Za-z0-9]{6}(?=\.)", "cc######", s)

    key = dict(argv0=r["argv0"], cwd=r["cwd"], args=list(map(canonical, r["args"])),
               inputs=sorted((canonical(i["path"]), i.get("sha256", ""))
                             for i in r["inputs"] + r.get("response_files", [])))
    env = r.get("env", {})
    if values := {k: env[k] for k in ("LD_RUN_PATH", "LDEMULATION", "GNUTARGET") if k in env}:
        key["env"] = values
    return hashlib.sha256(json.dumps(key, sort_keys=True).encode()).hexdigest()[:24]


def regular(root, name):
    path = root / name
    require(path.resolve(strict=True) == path and path.is_file(), f"unsafe file {name}")
    return path


def metadata(root, cpv, expected):
    require(re.fullmatch(r"[\w+.-]+/[\w+.-]+-\d[\w.]*?(?:-r\d+)?", cpv)
            and cpv.split("/")[0] not in (".", ".."), "expected exact CPV")
    require(regular(root, "status").read_text().strip() == "0", "build failed")
    installed = json.loads(regular(root, "records/installed.json").read_bytes())
    require(installed["target"] == cpv, "installed target mismatch")
    effective = json.loads(regular(root, "effective.json").read_bytes())
    for key, value in expected.items():
        flags = effective[key].split()
        require(flags == value.split(), f"unexpected {key}")
        if key != "LDFLAGS":
            require(flags[:3] == DEFAULT.split() and set(flags[3:]) <= {
                "-g3", "-fgnu89-inline", "-fcommon", "-fno-eliminate-unused-debug-symbols",
                "-fno-eliminate-unused-debug-types"}, f"unsupported debug {key}")
    return {k: effective[k] for k in ("CFLAGS", "CXXFLAGS", "LDFLAGS")}


def classify(r, cpv):
    cwd, out = r["cwd"], r["output"]
    home = f"/var/tmp/portage/{cpv}/"
    require(os.path.normpath(cwd).startswith(home) and cwd == os.path.normpath(cwd),
            "cwd outside exact CPV")
    env = r.get("env", {})
    category, pf = cpv.split("/")
    require(r.get("cpv", cpv) == cpv and env.get("CATEGORY", category) == category
            and env.get("PF", pf) == pf, "record CPV mismatch")
    require(r["flavor"] == "bfd" and r.get("mode", "bfd") == "bfd", "expected GNU ld")
    require(type(r["exit"]) is int and out, "invalid link outcome")
    full = os.path.join(cwd, out)
    if (PROBE.fullmatch(os.path.basename(out)) or out == "/dev/null"
            or any(d in full for d in PROBE_DIRS)
            or env.get("EBUILD_PHASE") == "configure"):
        return "configure probe"
    if r["exit"]:
        return "failed link"
    if r["output_kind"] == "rel":
        return "relocatable"
    require(r["output_kind"] in ("exec", "dyn") and r["depfile"] is True
            and not r.get("output_error"), "incomplete ELF link")
    require(re.fullmatch("[a-f0-9]{64}", r["output_sha256"]) and r["output_size"] > 0,
            "invalid reference output")
    return None


def dwarf(path):
    proc = subprocess.run(["readelf", "-W", "-S", "-wi", "-wN", path],
                          capture_output=True, timeout=60, check=True)
    text = proc.stdout.decode(errors="replace")
    info = re.search(r"\]\s+\.z?debug_info\s+PROGBITS\s+\w+\s+\w+\s+([\da-fA-F]+)", text)
    units = text.count("(DW_TAG_compile_unit)")
    producers = re.findall(r"DW_AT_producer\s*:\s*(?:\([^\n]*?\):?\s*)*([^\n]+)", text)
    require(info and int(info[1], 16) and units and len(producers) == units and not proc.stderr,
            "missing or malformed DWARF compilation units")
    for producer in producers:
        opts = [x for x in producer.split() if x.startswith("-O")]
        debug = [x for x in producer.split() if re.fullmatch(r"-g(?:gdb)?[0-3]?", x)]
        require(opts and opts[-1] == "-O0" and debug and not debug[-1].endswith("0"),
                f"non-debug DWARF producer {producer}")
    return int(info[1], 16), producers


def inspect_inputs(replay, args, r, cache, producers):
    direct, paths = [], {}
    cwd = r["cwd"]
    output = os.path.normpath(os.path.join(cwd, r["output"]))
    require(".." not in Path(r["output"]).parts or not r["output"].startswith("/"),
            "unsafe absolute output")
    operands = set()

    def add_args(words):
        for word in words:
            if word and not word.startswith(("-", "@")):
                operands.add(os.path.normpath(os.path.join(cwd, word)))

    add_args(r["args"])
    responses = r.get("response_files", [])
    for index, i in enumerate(responses + r["inputs"]):
        digest = i["sha256"]
        require(re.fullmatch("[a-f0-9]{64}", digest) and "error" not in i, "bad input")
        name = os.path.normpath(os.path.join(cwd, i["path"]))
        real = i.get("real", name)
        require(real.startswith("/") and os.path.normpath(real) == real, "unsafe input path")
        if "real" not in i and i["path"].startswith("/"):
            require(".." not in Path(i["path"]).parts, "unresolved input path")
        for link in i.get("symlinks", []):
            loc, target = link["link"], link["target"]
            require(loc.startswith("/") and os.path.normpath(loc) == loc
                    and not target.startswith("/") and ".." not in Path(target).parts,
                    f"unsafe symlink {loc}")
        require(output not in (name, real) and paths.setdefault(real, digest) == digest,
                "overlapping inputs or output")
        obj = args.scratch / digest
        if digest not in cache:
            blob = regular(args.store, f"{digest[:2]}/{digest}.zst")
            require(replay.unpack(blob, obj) and replay.sha256(obj) == digest,
                    f"corrupt store object {digest}")
            with obj.open("rb") as f:
                cache[digest] = (obj.stat().st_size, f.read(20))
        size, header = cache[digest]
        require(size == i["size"], f"input size mismatch {digest}")
        if index < len(responses):
            add_args(shlex.split(obj.read_text(errors="surrogateescape")))
            continue
        if name.startswith(("/usr/", "/lib/", "/lib64/")) or name not in operands:
            continue
        if not (header.startswith(b"\x7fELF\x02\x01") and header[16:20] == b"\x01\0>\0"):
            require(not name.endswith((".o", ".lo", ".obj")) and
                    not (header.startswith(b"\x7fELF") and header[16:18] in (b"\1\0", b"\0\1")),
                    f"invalid x86-64 ELF object {name}")
            continue
        if digest not in producers:
            length, values = dwarf(obj)
            producers[digest] = dict(debug_info_bytes=length, producers=values)
        direct.append(dict(path=i["path"], sha256=digest))
    require(direct, "no direct debug objects")
    return direct


def validate(replay, root, base, scratch, report, expected, timeout):
    cpv = report["cpv"]
    report["effective"] = metadata(root, cpv, expected)
    links = root / "records/links-bfd"
    require(links.resolve(strict=True) == links and links.is_dir(), "unsafe links directory")
    # A nested user namespace may not mount another procfs over bubblewrap's
    # masked proc entries. Ordinary debug links need no process information.
    args = SimpleNamespace(store=root / "store", base=base, scratch=scratch, linker="ref-bfd", empty_proc=True,
                           root_links=replay.base_root_links(base), compare_bytes=True,
                           timeout=timeout, keep_outputs=scratch, argv0=None, llvm_plugin=None)
    cache, tools = {}, None
    for file in sorted(links.glob("*.json")):
        report["record"] = file.name
        raw = regular(links, file.name).read_bytes()
        r = json.loads(raw)
        reason = classify(r, cpv)
        cid = case_id(r)
        if reason:
            report["excluded"].append(dict(record=file.name, case_id=cid, reason=reason,
                                           output=r["output"], exit=r["exit"],
                                           expected_failure=reason == "configure probe" and r["exit"] != 0))
            continue
        require(cid not in report["evidence"], f"duplicate case {cid}")
        require(r.get("root_symlinks", args.root_links) == args.root_links, "root links mismatch")
        direct = inspect_inputs(replay, args, r, cache, report["objects"])
        if tools is None:
            binary = base / replay.REFERENCE["ref-bfd"][0].lstrip("/")
            require(replay.sha256(binary) == LINKER, "wrong reference GNU ld")
            tools = replay.prepare_tools(args)["bfd"]
        result = replay.replay_record(args, *tools, r, cid)
        identical = (result["status"] == "identical" and result.get("exit") == 0
                     and result.get("output_sha256") == r["output_sha256"])
        report["evidence"][cid] = dict(reference=r["output_sha256"], actual=result.get("output_sha256"),
                                       exit=result.get("exit"), identical=identical,
                                       error=result.get("stderr", ""), status=result["status"],
                                       size=r["output_size"], record=file.name, direct_objects=direct,
                                       capture_sha256=hashlib.sha256(raw).hexdigest(),
                                       gcc_lto=result.get("gcc_lto"))
        require(identical, f"GNU ld replay {result['status']}")
        kept = Path(result["kept"])
        with kept.open("rb") as f:
            header = f.read(20)
        require(kept.stat().st_size == r["output_size"] and header.startswith(b"\x7fELF\2\1")
                and header[16:20] == bytes([{"exec": 2, "dyn": 3}[r["output_kind"]], 0, 62, 0]),
                "replayed ELF kind or size mismatch")
        kept.unlink()
        require(regular(links, file.name).read_bytes() == raw, "record changed during replay")
    report.pop("record", None)
    require(report["evidence"], "no eligible links")
    report["ok"] = True


def worker():
    import replay

    cpv, expected, timeout = json.load(sys.stdin)
    report = dict(ok=False, cpv=cpv, configuration="debug", evidence={}, excluded=[], objects={})
    try:
        validate(replay, Path("/capture"), Path("/base"), Path("/tmp"), report, expected, timeout)
    except (Exception, SystemExit) as exc:
        report["error"] = f"{type(exc).__name__}: {exc}"
    print(json.dumps(report))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--corpus", type=Path, required=True)
    parser.add_argument("--base", type=Path, required=True)
    parser.add_argument("--cpv", required=True)
    parser.add_argument("--cflags", default=DEFAULT)
    parser.add_argument("--cxxflags", default=DEFAULT)
    parser.add_argument("--ldflags", default=LDFLAGS)
    parser.add_argument("--timeout", type=int, default=120, help="seconds per link")
    opts = parser.parse_args()
    expected = dict(CFLAGS=opts.cflags, CXXFLAGS=opts.cxxflags, LDFLAGS=opts.ldflags)
    here = Path(__file__).resolve()
    try:
        require(opts.timeout > 0, "positive timeout required")
        patch = shutil.which("patchelf")
        require(patch, "patchelf required")
        # Contain even restoration, readelf and base tool preparation. replay_record
        # creates a second, empty-root sandbox for the actual link.
        command = [
            "unshare", "-Ur", "bwrap", "--unshare-all", "--die-with-parent", "--new-session",
            "--cap-add", "CAP_SYS_CHROOT", "--clearenv", "--setenv", "PATH", "/tools:/usr/bin:/usr/sbin:/bin",
            "--setenv", "LC_ALL", "C", "--ro-bind", "/usr", "/usr",
            "--symlink", "usr/lib", "/lib", "--symlink", "usr/lib64", "/lib64",
            "--symlink", "usr/bin", "/bin", "--dev", "/dev", "--proc", "/proc", "--tmpfs", "/tmp",
            "--ro-bind", patch, "/tools/patchelf", "--ro-bind", here, "/tools/check_capture.py",
            "--ro-bind", here.parent.parent / "replay.py", "/tools/replay.py",
            "--ro-bind", opts.base.resolve(strict=True), "/base",
            "--ro-bind", opts.corpus.resolve(strict=True), "/capture",
            "--chdir", "/", "/usr/bin/python3", "-I", "-c",
            "import sys; sys.path.insert(0, '/tools'); import check_capture; check_capture.worker()"]
        proc = subprocess.run(command, input=json.dumps([opts.cpv, expected, opts.timeout]),
                              capture_output=True, text=True)
        require(proc.returncode == 0, proc.stderr.strip() or "sandbox failed")
        report = json.loads(proc.stdout)
    except (OSError, ValueError) as exc:
        report = dict(ok=False, cpv=opts.cpv, error=str(exc))
    print(json.dumps(report, sort_keys=True))
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
