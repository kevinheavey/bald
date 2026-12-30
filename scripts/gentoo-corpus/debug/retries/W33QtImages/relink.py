"""Extra check inside a clean, offline pilot guest. Only run the pinned GNU linker."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

import replay
from check_capture import LINKER, require


def main():
    evidence = json.loads(Path("/evidence.json").read_bytes())
    record = Path("/links") / evidence["record"]
    require(replay.sha256(record) == evidence["capture_sha256"], "changed link record")
    link = json.loads(record.read_bytes())
    ld = Path(replay.REFERENCE["ref-bfd"][0])
    require(replay.sha256(ld) == LINKER, "wrong guest linker")
    root = Path("/restored")
    root.mkdir()
    problems = replay.restore(link, Path("/store"), root, replay.base_root_links(Path("/")))
    require(not problems, str(problems))
    require(not replay.has_gcc_lto_ir(link, root), "unexpected LTO input")
    (root / "tmp").mkdir(exist_ok=True)

    # Supply only the reference linker and its own runtime, outside ld's
    # library search path. Resolve the trusted linker, never the application.
    tools = root / "corpus-tool"
    tools.mkdir()
    shutil.copy(ld, tools)
    listing = subprocess.check_output(["ldd", ld], text=True)
    for library in re.findall(r"(/\S+) \(", listing):
        shutil.copy(library, tools)

    def enter():
        os.chroot(root)
        os.chdir(link["cwd"])

    cmd = ["/corpus-tool/ld-linux-x86-64.so.2", "--library-path", "/corpus-tool",
           "/corpus-tool/ld.bfd", *replay.linker_args(link, root)]
    env = {k: v for k, v in link["env"].items() if k in replay.LINKER_ENV}
    subprocess.run(cmd, preexec_fn=enter, env=dict(env, LC_ALL="C"), check=True, timeout=120)
    actual = replay.sha256(root / evidence["output"].lstrip("/"))
    require(actual == link["output_sha256"] == evidence["sha256"], "relink hash mismatch")
    print(json.dumps(dict(record=evidence["record"], linker=LINKER, sha256=actual)))


if __name__ == "__main__":
    main()
