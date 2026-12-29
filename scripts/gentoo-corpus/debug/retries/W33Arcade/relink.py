"""Repeat the named non-LTO link in an empty root inside the offline guest."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from check_capture import LINKER, classify, require


def named_link(records, cpv):
    target = cpv.split("/")[1].split("-")[0]
    matches = [r for r in records if r["output"] == target and not classify(r, cpv)
               and r["env"].get("EBUILD_PHASE") == "compile"]
    require(len(matches) == 1, f"expected one successful compile-phase link of {target}")
    return matches[0]


def relink():
    import replay

    corpus = Path("/corpus")
    cpv = Path("/seed/packages").read_text().strip()
    files = (corpus / "records/links-bfd").glob("*.json")
    record = named_link((json.loads(p.read_bytes()) for p in files), cpv)
    original = Path(record["cwd"]) / record["output"]
    require(original.resolve(strict=True) == original and original.is_file()
            and replay.sha256(original) == record["output_sha256"], "wrong original ELF")
    output = corpus / "final.elf"
    shutil.copyfile(original, output)
    output.chmod(0o444)

    linker = Path(replay.REFERENCE["ref-bfd"][0])
    require(replay.sha256(linker) == LINKER, "unexpected reference linker")
    root = Path(tempfile.mkdtemp())
    problems = replay.restore(record, corpus / "store", root, replay.base_root_links(Path("/")))
    require(not problems, problems)
    # No bind mounts. Give ld its own loader and libraries away from the link inputs.
    tools = root / "tools"
    tools.mkdir()
    for path in subprocess.check_output(["lddtree", "-l", linker], text=True).splitlines():
        shutil.copy(path, tools)
    loader, = tools.glob("ld-linux*")
    (root / "tmp").mkdir(exist_ok=True)
    env = {k: v for k, v in record["env"].items() if k in replay.LINKER_ENV}
    args = replay.linker_args(record, root)
    os.chroot(root)
    os.chdir(record["cwd"])
    subprocess.run(["/tools/" + loader.name, "--library-path", "/tools", "/tools/ld.bfd", *args],
                   env=dict(env, LC_ALL="C"), check=True, stdout=sys.stderr, timeout=120)
    digest = replay.sha256(Path(record["output"]))
    require(digest == record["output_sha256"], "GNU ld replay differs")
    print(digest)


if __name__ == "__main__":
    relink()
