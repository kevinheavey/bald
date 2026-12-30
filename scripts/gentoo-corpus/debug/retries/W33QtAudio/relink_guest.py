"""Restore and relink one checked QtAudio record inside a fresh offline guest."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

import replay


def relink():
    if not Path("/.dockerenv").exists():
        raise SystemExit("requires the disposable replay guest")
    evidence = json.loads(Path("/evidence.json").read_bytes())
    source = Path("/links") / evidence["record"]
    if replay.sha256(source) != evidence["capture_sha256"]:
        raise ValueError("link record changed")
    record = json.loads(source.read_bytes())
    binary = Path(replay.REFERENCE["ref-bfd"][0])
    if replay.sha256(binary) != evidence["linker_sha256"]:
        raise ValueError("wrong GNU ld")

    # Use ldd only on the verified base linker. Copy its loader and libs
    # separately so that the restored case needs neither mounts nor patchelf.
    root = Path("/restored")
    root.mkdir()
    tools = root / "corpus-tool"
    tools.mkdir()
    shutil.copy(binary, tools)
    libs = subprocess.check_output(["ldd", binary], text=True)
    for path in re.findall(r"(?<!\S)/\S+", libs):
        shutil.copy(path, tools)

    errors = replay.restore(record, Path("/store"), root, replay.base_root_links(Path("/")))
    if errors:
        raise ValueError(errors)
    (root / "tmp").mkdir(exist_ok=True)
    plugin = Path("/usr/libexec/gcc/x86_64-pc-linux-gnu/16/liblto_plugin.so")
    if replay.sha256(plugin) != replay.sha256(root / plugin.relative_to("/")):
        raise ValueError("wrong GCC linker plugin")
    env = {k: v for k, v in record["env"].items() if k in replay.LINKER_ENV}
    os.chroot(root)
    os.chdir(record["cwd"])
    cmd = ["/corpus-tool/ld-linux-x86-64.so.2", "--library-path", "/corpus-tool",
           "/corpus-tool/ld.bfd", *record["args"]]
    subprocess.run(cmd, env=dict(env, LC_ALL="C"), check=True, timeout=120)
    digest = replay.sha256(Path(record["output"]))
    if digest != evidence["output_sha256"]:
        raise ValueError(f"relink differs: {digest}")
    print(digest, record["output"], sep="  ")


if __name__ == "__main__":
    relink()
