"""Compile the selected proof modules from verification/ into a fresh LEAN_PATH."""

from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from functools import cache
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import subprocess
import sys


# Leave room for the concurrent Cargo build on four-CPU runners.
WORKERS = 3


def compile_module(name):
    output = Path(os.environ["LEAN_PATH"]) / f"{name}.olean"
    subprocess.run(["lean", "-DwarningAsError=true", "-o", output, f"{name}.lean"], check=True)


def build(modules):
    # Local imports use one unqualified module per line. Lean itself
    # resolves library imports and rejects any missing prerequisites.
    names = set(modules)
    imports = {}
    for name in modules:
        source = Path(f"{name}.lean").read_text()
        imports[name] = names.intersection(re.findall(r"^\s*import\s+(\w+)", source, re.MULTILINE))
    graph = TopologicalSorter(imports)
    graph.prepare()

    # Give long chains a head start while filling idle slots with independent proofs.
    @cache
    def depth(name):
        return 1 + max((depth(user) for user in imports if name in imports[user]), default=0)

    ready = []
    running = {}
    # On failure, join active compilers before the caller removes LEAN_PATH.
    with ThreadPoolExecutor(WORKERS) as pool:
        while graph.is_active():
            ready.extend(graph.get_ready())
            ready.sort(key=depth, reverse=True)
            while ready and len(running) < WORKERS:
                name = ready.pop(0)
                running[pool.submit(compile_module, name)] = name
            done, _ = wait(running, return_when=FIRST_COMPLETED)
            for task in done:
                task.result()
                graph.done(running.pop(task))


if __name__ == "__main__":
    build(sys.argv[1:])
