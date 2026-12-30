"""Check GNU ld output bytes in a fresh offline worker. Never run linked outputs."""

import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, "/w33")
import check_capture as gate
import replay


def relink(record, store, root, ld, libs):
    base = Path("/")
    symlinks = replay.base_root_links(base)
    gate.require(record.get("root_symlinks", symlinks) == symlinks, "unexpected root links")
    problems = replay.restore(record, store, root, symlinks)
    gate.require(not problems, str(problems))
    replay.restore_ld_so_conf(record, base, root)
    # This narrow recipe needs only the base's GCC plugin, never an LTO compiler.
    plugin = "/usr/libexec/gcc/x86_64-pc-linux-gnu/16/liblto_plugin.so"
    args = record["args"]
    gate.require(not record["response_files"] and args[:2] == ["-plugin", plugin]
                 and not any(re.match(r"@|--?plugin(?:=|$)", a) for a in args[2:])
                 and replay.sha256(root / plugin[1:]) == replay.sha256(plugin)
                 and not replay.has_gcc_lto_ir(record, root), "unexpected plugin or LTO")

    # Copy the verified base linker and its loader into a new root per link.
    tools = root / "tools"
    tools.mkdir()
    for binary in [ld, *libs]:
        shutil.copy(binary, tools)
    (root / "tmp").mkdir(exist_ok=True)
    output = root / record["cwd"].lstrip("/") / record["output"]
    gate.require(not output.exists(), "stale output")
    env = {k: v for k, v in record["env"].items() if k in replay.LINKER_ENV}
    env["LC_ALL"] = "C"

    def enter():
        os.chroot(root)
        os.chdir(record["cwd"])

    subprocess.run(["/tools/ld-linux-x86-64.so.2", "--library-path", "/tools",
                    "--argv0", record["argv0"], "/tools/ld.bfd", *args],
                   env=env, preexec_fn=enter, timeout=120, check=True)
    with output.open("rb") as f:
        header = f.read(20)
    kind = {"exec": 2, "dyn": 3}[record["output_kind"]]
    gate.require(header.startswith(b"\x7fELF\2\1") and header[16:] == bytes([kind, 0, 62, 0]),
                 "unexpected ELF output")
    digest = replay.sha256(output)
    gate.require(output.stat().st_size == record["output_size"] and digest == record["output_sha256"],
                 f"relink differs: {record['output']}")
    return digest


def main():
    gate.require(Path("/.dockerenv").is_file(), "Docker guest required")
    ld = Path(replay.REFERENCE["ref-bfd"][0])
    gate.require(replay.sha256(ld) == gate.LINKER, "wrong reference linker")
    libs = re.findall(r"/[^\s()]+", subprocess.check_output(["ldd", ld], text=True))
    results = {}
    for path in sorted(Path("/w33/evidence").iterdir()):
        corpus = Path("/captures") / path.name
        evidence = json.loads(path.read_bytes())
        cpv = evidence["cpv"]
        results[cpv] = {}
        for name, link in evidence["links"].items():
            file = gate.regular(corpus, "records/links-bfd/" + link["record"])
            gate.require(replay.sha256(file) == link["record_sha256"], "changed link record")
            record = json.loads(file.read_bytes())
            gate.require(gate.classify(record, cpv) is None and record["output"] == name
                         and record["output_sha256"] == link["sha256"], "record mismatch")
            with tempfile.TemporaryDirectory() as temp:
                results[cpv][name] = relink(record, corpus / "store", Path(temp), ld, libs)
    gate.require(results and all(results.values()), "no verified links")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
