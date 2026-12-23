"""Link random objects with random lld-link options and check Bald's files.

The generators are Rust programs, which also say how to repeat a finding:
fuzz-options-pe and fuzz-weak-resolution-pe in
crates/bald-test-support-fuzz/examples. Seeds are fixed, so that a failure repeats. For new
ones, run a generator itself for some time, as clanker-docs/pe-link-options.md
says.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import sys
import tempfile

GENERATORS = {"fuzz-options-pe": 100, "fuzz-weak-resolution-pe": 20}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=59, help="the first seed of all")
    args = parser.parse_args()
    build = ["cargo", "build", "--quiet", "--locked", "-p", "bald-test-support-fuzz"]
    subprocess.run(build + [x for name in GENERATORS for x in ("--example", name)], check=True)
    target = Path(os.environ.get("CARGO_TARGET_DIR", "target"))
    # Bald takes the name that it was called by for its flavor.
    bald = Path(os.environ["BALD_DIR"], "lld-link").resolve()

    def run(work, name, seed):
        return subprocess.run([target / "debug/examples" / name, "--seed", str(seed), "--seeds", str(GENERATORS[name]),
                               "--bald", bald, "--work", Path(work, f"{name}-{seed}"),
                               "--checker", Path(os.environ["LEAN_PATH"], "PeLinkRuntimeReplay")],
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)

    with tempfile.TemporaryDirectory() as work, ThreadPoolExecutor(os.cpu_count()) as pool:
        jobs = [pool.submit(run, work, name, args.seed + 1000 * part) for part in range(4) for name in GENERATORS]
        failed = False
        for job in jobs:
            result = job.result()
            # A missing tool must not pass for a run.
            failed |= result.returncode != 0 or "skipping" in result.stdout
            print(result.stdout if failed else result.stdout.splitlines()[-1])
    sys.exit(failed)


if __name__ == "__main__":
    main()
