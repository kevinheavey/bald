"""Check one W33 link in the clean verifier container. Never run the result."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import check_capture as gate
import replay
from verify import verify


def compare(root, record, store):
    # Only the recorded filesystem and an isolated copy of the trusted base
    # linker are visible to ld. These five non-LTO cases need no mounts.
    linker = Path(replay.REFERENCE["ref-bfd"][0])
    gate.require(replay.sha256(linker) == gate.LINKER, "wrong base GNU ld")
    links = replay.base_root_links(Path("/"))
    gate.require(record.get("root_symlinks", links) == links, "changed root links")
    problems = replay.restore(record, store, root, links)
    gate.require(not problems, str(problems))
    plugin = Path("/usr/libexec/gcc/x86_64-pc-linux-gnu/16/liblto_plugin.so")
    gate.require(replay.gcc_lto_plugin(record["args"]) == str(plugin)
                 and replay.sha256(root / plugin.relative_to("/")) == replay.sha256(plugin),
                 "wrong GCC linker plugin")
    replay.restore_ld_so_conf(record, Path("/"), root)
    (root / "tmp").mkdir(exist_ok=True)
    tools = root / "corpus-tool"
    tools.mkdir()
    loader = Path("/lib64/ld-linux-x86-64.so.2")
    libraries = subprocess.check_output([loader, "--list", linker], text=True)
    for path in [loader, linker, *re.findall(r"=> (/\S+) ", libraries)]:
        shutil.copy(path, tools)
    cwd = record["cwd"]

    def enter():
        os.chroot(root)
        os.chdir(cwd)

    env = {k: v for k, v in record["env"].items() if k in replay.LINKER_ENV}
    command = [f"/corpus-tool/{loader.name}", "--inhibit-cache", "--library-path",
               "/corpus-tool", "/corpus-tool/ld.bfd", *replay.linker_args(record, root)]
    subprocess.run(command, preexec_fn=enter, env=dict(env, LC_ALL="C"), check=True, timeout=120)
    output = root / cwd.lstrip("/") / record["output"]
    digest = replay.sha256(output)
    gate.require(output.stat().st_size == record["output_size"] and digest == record["output_sha256"],
                 "GNU ld output differs")
    with output.open("rb") as stream:
        header = stream.read(20)
    kind = {"exec": 2, "dyn": 3}[record["output_kind"]]
    gate.require(header.startswith(b"\x7fELF\x02\x01") and header[16:20] == bytes([kind, 0, 62, 0]),
                 "wrong replayed x86-64 ELF kind")
    return digest


if __name__ == "__main__":
    gate.require(Path("/.dockerenv").is_file(), "use the offline verifier container")
    cpv = sys.argv[1]
    capture = Path("/recaptured") / cpv.replace("/", "__")
    result = verify(capture, cpv)
    record = json.loads((capture / "records/links-bfd" / result["link"]["record"]).read_bytes())
    with tempfile.TemporaryDirectory() as tmp:
        result["replay_sha256"] = compare(Path(tmp), record, capture / "store")
    print(json.dumps(result, indent=2, sort_keys=True))
