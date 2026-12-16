"""Replay the temporary LLVM corpus through the same Bald checks as package builds."""

import json
import os
from pathlib import Path
import subprocess
import sys

import run
import validation


def main(bald, work):
    driver, validator = run.build_tools()
    corpus = work / "corpus"
    checks = work / "checks"
    directory = checks / "bald"
    names = list(json.loads((corpus / "corpus.json").read_text())["workloads"])
    log = work / "links.jsonl"
    env = {**os.environ, **validation.environment(validator, directory, names),
           "UPSTREAM_LINKS": str(log), "UPSTREAM_LINKER": str(bald)}
    # Only the untimed CI replay uses the wrapper. The reference arm runs LLD directly.
    subprocess.run(["uv", "run", "--managed-python", "--with", "lit==18.1.8", "--with", "psutil==7.2.2",
                    "--script", "scripts/bench-llvm-multisource.py", "run", "--corpus", corpus,
                    "--work", checks, "--bald", driver, "--jobs", "4", "--timeout", "180"],
                   env=env, check=True)
    records = run.verify_programs(directory, log, names, bald)
    report = validation.Report(Path("target/upstream-validation/llvm.json"))
    report.add("LLVM MultiSource", validation.check_records(records, names))
    report.finish()


if __name__ == "__main__":
    main(Path(sys.argv[1]).absolute(), Path(sys.argv[2]).resolve())
