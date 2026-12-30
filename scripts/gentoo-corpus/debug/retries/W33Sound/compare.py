"""Additional no-mount GNU ld comparison inside a fresh, offline pilot guest."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_capture as gate
import replay
import verify
from stage import PLAN, check


def compare(record, store, root):
    """Restore into an empty directory and give only the reference linker access to it."""
    base = Path("/")
    binary = check(Path(replay.REFERENCE["ref-bfd"][0]), gate.LINKER)
    links = replay.base_root_links(base)
    gate.require(record.get("root_symlinks", links) == links, "unexpected root links")
    problems = replay.restore(record, store, root, links)
    gate.require(not problems, f"restore failed: {problems}")
    plugin = Path(replay.gcc_lto_plugin(record["args"]))
    gate.require(plugin == Path("/usr/libexec/gcc/x86_64-pc-linux-gnu/16/liblto_plugin.so")
                 and replay.sha256(root / plugin.relative_to("/")) == replay.sha256(plugin),
                 "unexpected GCC plugin")
    # Invoke the pilot loader explicitly, without patching ld or binding a host tool tree.
    tools = root / "tools"
    tools.mkdir()
    shutil.copy2(binary, tools)
    libraries = subprocess.check_output(["ldd", binary], text=True)
    for path in re.findall(r"\s(/[^\s]+)", libraries):
        shutil.copy2(path, tools)
    cwd = root / record["cwd"].lstrip("/")
    output = cwd / record["output"]
    gate.require(not output.exists() and not output.is_symlink(), "pre-existing link output")
    (root / "tmp").mkdir(exist_ok=True)
    os.chown(cwd, 65534, 65534)

    def enter():
        os.chroot(root)
        os.chdir(record["cwd"])
        os.setgroups([])
        os.setgid(65534)
        os.setuid(65534)

    subprocess.run(["/tools/ld-linux-x86-64.so.2", "--library-path", "/tools", "/tools/ld.bfd",
                    *record["args"]], preexec_fn=enter, env={"LC_ALL": "C"}, check=True, timeout=120)
    with output.open("rb") as stream:
        header = stream.read(20)
    kind = {"exec": 2, "dyn": 3}[record["output_kind"]]
    gate.require(header.startswith(b"\x7fELF\2\1") and header[16:20] == bytes([kind, 0, 62, 0]),
                 "wrong ELF output")
    actual = replay.sha256(output)
    gate.require(actual == record["output_sha256"] and output.stat().st_size == record["output_size"],
                 f"{record['output']}: GNU ld output differs")
    return actual


def main():
    gate.require(Path("/.dockerenv").is_file() and os.getuid() == 0, "verification guest only")
    jobs = json.loads(check(Path("/audit/plan.json"), PLAN).read_bytes())["jobs"]
    reports = Path("/reports")
    reports.mkdir()
    failed = False
    for cpv in sys.argv[1:]:
        name = cpv.replace("/", "__")
        capture = Path("/audit/captures") / name
        try:
            report = verify.verify(capture, cpv, jobs[cpv])
            for link in report["links"].values():
                path = gate.regular(capture, "records/links-bfd/" + link["record"])
                with tempfile.TemporaryDirectory() as tmp:
                    root = Path(tmp) / "root"
                    root.mkdir()
                    link["replay_sha256"] = compare(json.loads(path.read_bytes()), capture / "store", root)
            (reports / (name + ".json")).write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
            print(cpv, report["effective"]["A"], len(report["objects"]), "objects,",
                  len(report["links"]), "matching links", flush=True)
        except Exception as error:
            print(cpv, type(error).__name__, error, file=sys.stderr)
            failed = True
    return int(failed)


if __name__ == "__main__":
    sys.exit(main())
