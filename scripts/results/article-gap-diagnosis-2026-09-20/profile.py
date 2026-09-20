"""Untimed phase and PMU diagnostics, separate from paired wall measurements."""

import os, subprocess, sys
from pathlib import Path
from measure import BINS, HERE

sys.path.insert(0, str(HERE.parents[2] / "scripts"))
from bench_env import controlled_environment

root = Path("/tmp/bald-gap-diagnosis")
env = controlled_environment()
env["BALD_CACHE"] = "off"
for workload, reuse in [
    ("godot-debug", False),
    ("blender-release", False),
    ("clang-release", False),
    ("clang-release", True),
]:
    for arm, binary in BINS.items():
        key = f"{workload}.{'reuse' if reuse else 'fresh'}.{arm}"
        out = root / "profile.out"
        cwd = Path("/dev/shm/bald-article-inputs/bench") / workload
        command = [binary, "@rsp", "--no-fork", "-o", str(out)]

        def prepare():
            out.unlink(missing_ok=True)
            if reuse:
                subprocess.run(
                    command,
                    cwd=cwd,
                    env=env,
                    check=True,
                    stdout=subprocess.DEVNULL,
                    stderr=subprocess.DEVNULL,
                )

        for n in range(3):
            prepare()
            r = subprocess.run(
                command + (["--stats"] if arm == "bald" else ["--perf", "--stats"]),
                cwd=cwd,
                env=env,
                capture_output=True,
                text=True,
                check=True,
            )
            (HERE / f"{key}.phase{n}.txt").write_text(r.stdout + r.stderr)
        prepare()
        r = subprocess.run(
            [
                "perf",
                "stat",
                "-x,",
                "-e",
                "task-clock,cycles,instructions,page-faults,context-switches,cpu-migrations",
                "-o",
                str(HERE / (key + ".stat.csv")),
                "--",
                *command,
            ],
            cwd=cwd,
            env=env,
            capture_output=True,
            text=True,
            check=True,
        )
        prepare()
        data = root / (key + ".perf")
        r = subprocess.run(
            [
                "perf",
                "record",
                "-q",
                "-F",
                "499",
                "-e",
                "cycles",
                "--call-graph",
                "dwarf,8192",
                "-o",
                str(data),
                "--",
                *command,
            ],
            cwd=cwd,
            env=env,
            capture_output=True,
            text=True,
            check=True,
        )
        (HERE / (key + ".record.txt")).write_text(r.stderr)
        with (HERE / (key + ".perf.txt")).open("w") as f:
            subprocess.run(
                [
                    "perf",
                    "report",
                    "--stdio",
                    "--no-children",
                    "--no-inline",
                    "--call-graph",
                    "none",
                    "--percent-limit",
                    "0.5",
                    "--sort",
                    "symbol",
                    "-i",
                    str(data),
                ],
                stdout=f,
                stderr=subprocess.DEVNULL,
                check=True,
            )
        out.unlink(missing_ok=True)
        print(key, flush=True)
