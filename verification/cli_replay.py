"""Check the Lean ELF argument rules against the parser, without linking."""
from itertools import product
import json
import os
from pathlib import Path
import subprocess
import tempfile

from link_probe import build_probe

HERE = Path(__file__).resolve().parent
MODES = ("-r", "-pie", "-shared", "-no-pie")
LOCAL = ("-Bstatic", "-Bdynamic", "--as-needed", "--no-as-needed",
         "--whole-archive", "--no-whole-archive")
BRACKETS = ("--push-state", "--pop-state")


def cases():
    yield ()
    for size in range(1, 6):
        yield from product(MODES, repeat=size)
    for key in ("-l", "-o"):
        yield (key,)
        for w in (*MODES, *LOCAL, *BRACKETS, "-l", "-o", "--", "-mi386pep", "λ"):
            yield (key, w, "-l", "after")
            yield ("--push-state", key, w, "--pop-state", "-l", "x")
    for a, b, c in product((*MODES, *LOCAL, *BRACKETS), repeat=3):
        yield (a, "-l", "one", b, "-l", "two", c, "-l", "one")
        yield (a, "--push-state", b, "--push-state", c, "-l", "in",
               "--pop-state", "-l", "mid", "--pop-state", "-l", "out")
    yield (*(["--push-state", "--whole-archive"] * 64), *(["--pop-state"] * 64), "-l", "last")


def probe(root):
    events = subprocess.run(
        ["cargo", "build", "--locked", "--no-default-features", "-p", "bald-args",
         "--message-format=json-render-diagnostics"],
        cwd=HERE.parent, check=True, text=True, stdout=subprocess.PIPE,
    ).stdout
    exe = root / "cli_probe"
    build_probe(HERE / "cli_probe.rs", exe, {"bald_args", "bald_args_common", "bald_par"},
                events=(e for e in map(json.loads, events.splitlines()) if e["reason"] == "compiler-artifact"))
    return exe


def main():
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp).resolve()
        env = dict(os.environ, LEAN_PATH=str(root))
        lean = ["lean", "-DwarningAsError=true"]
        for module in ("CliMode", "CliArgs", "CliHistory", "CliDeferred", "CliSlots", "CliGroups"):
            subprocess.run([*lean, "-o", root / f"{module}.olean", f"{module}.lean"],
                           check=True, cwd=HERE, env=env)
        inputs = ["\t".join((driver, *args))
                  for driver in ("ld.bfd", "ld.lld") for args in cases()]
        tuning = ("--threads=x", "--threads=2", "--threads=4097", "--threads=4096", "--threads=0",
                  "--error-limit=x", "--error-limit=0", "--error-limit=13",
                  "--hash-style=bad", "--hash-style=sysv", "--hash-style=gnu")
        for size in range(1, 5):
            inputs.extend("\t".join(("ld.lld", *args)) for args in product(tuning, repeat=size))
        data = "\n".join(inputs) + "\n"

        def run(cmd):
            return subprocess.run(cmd, cwd=HERE, env=env, input=data, text=True,
                                  stdout=subprocess.PIPE, check=True).stdout.splitlines()

        expected = run([*lean, "--run", "CliReplay.lean"])
        observed = run([probe(root)])
        for argv, want, got in zip(inputs, expected, observed, strict=True):
            if got != want:
                raise SystemExit(f"{argv!r}\nLean: {want}\nBald: {got}")
        print(f"ELF CLI: {len(inputs)} invocations agree")


if __name__ == "__main__":
    main()
