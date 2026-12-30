"""Recheck these non-LTO GNU links in empty roots inside a fresh offline guest."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import check_capture as gate
import replay


def relink(files, store, record):
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        links = replay.base_root_links(Path("/"))
        gate.require(record.get("root_symlinks", links) == links, "wrong base links")
        problems = replay.restore(record, store, root, links)
        gate.require(not problems, f"incomplete restoration: {problems[:3]}")
        (root / "tmp").mkdir(exist_ok=True)
        # Keep the linker's own libraries separate from its input search paths.
        tools = root / "tools"
        tools.mkdir()
        for path in files:
            shutil.copy(path, tools / path.name)

        def enter():
            os.chroot(root)
            os.chdir(record["cwd"])

        output = os.path.join(record["cwd"], record["output"])
        path = root / replay.resolve_in(root, output)[0].lstrip("/")
        gate.require(not path.exists(), "output present before replay")
        cmd = ["/tools/ld-linux-x86-64.so.2", "--library-path", "/tools", "--argv0",
               record["argv0"], "/tools/ld.bfd", *replay.linker_args(record, root)]
        env = {k: v for k, v in record["env"].items() if k in replay.LINKER_ENV}
        subprocess.run(cmd, preexec_fn=enter, env=dict(env, LC_ALL="C"), timeout=120, check=True)
        return replay.sha256(path)


def main():
    gate.require(Path("/.dockerenv").is_file() and os.uname().nodename == "corpus", "guest only")
    linker = Path(replay.REFERENCE["ref-bfd"][0])
    gate.require(replay.sha256(linker) == gate.LINKER, "wrong reference linker")
    # ldd only inspects the hash-checked GNU linker in the pristine base.
    deps = subprocess.check_output(["ldd", linker], text=True).split()
    files = [linker, *(Path(s) for s in deps if s.startswith("/"))]
    report = {}
    for path in sorted(Path("/results").glob("*/*/evidence.json")):
        evidence = json.loads(path.read_bytes())
        cpv = evidence["cpv"]
        corpus = path.parent / "corpus"
        gate.require(path.parent == Path("/results") / cpv and cpv not in report, "wrong replay CPV")
        report[cpv] = {}
        for name, link in evidence["links"].items():
            raw = gate.regular(corpus, "records/links-bfd/" + link["record"])
            record = json.loads(raw.read_bytes())
            gate.require(gate.classify(record, cpv) is None and gate.case_id(record) == link["case_id"]
                         and Path(record["output"]).name == name, "ineligible replay")
            sha = relink(files, corpus / "store", record)
            gate.require(sha == link["sha256"] == record["output_sha256"], f"replay differs: {name}")
            report[cpv][name] = sha
    gate.require(report and all(report.values()), "empty replay")
    Path("/replayed.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
