"""Compile the selected proof modules from verification/ into a fresh LEAN_PATH."""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from functools import cache
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import subprocess


# A concurrent Cargo build ends first, so use its CPU as well. More workers than
# this could run out of memory.
WORKERS = min(os.cpu_count() or 4, 4)
# These read whole files byte by byte, 20 times slower without optimization.
OPTIMIZED = {"CoreLinkSha"}


def compile_module(name, out, native):
    args = ["lean", "-DwarningAsError=true", "-o", out / f"{name}.olean"]
    if native:
        args.extend(["-c", out / f"{name}.c"])
    subprocess.run([*args, f"{name}.lean"], check=True)


def compile_object(name, out, level):
    source = out / f"{name}.c"
    level = max(level, 2) if name in OPTIMIZED else level
    subprocess.run(["leanc", f"-O{level}", "-c", source, "-o", source.with_suffix(".o")], check=True)


def local_imports(name):
    source = Path(f"{name}.lean").read_text()
    return set(re.findall(r"^\s*import\s+(\w+)", source, re.MULTILINE))


def build(modules, executables, dependencies=False, level=0):
    out = Path(os.environ["LEAN_PATH"])
    # Local imports use one unqualified module per line. Lean itself
    # resolves library imports and rejects any missing prerequisites.
    pending = list(dict.fromkeys(modules + executables))
    names = set(pending)
    imports = {}
    while pending:
        name = pending.pop()
        found = local_imports(name)
        if dependencies:
            for dep in sorted(found - names):
                if Path(f"{dep}.lean").is_file():
                    pending.append(dep)
                    names.add(dep)
        imports[name] = names.intersection(found)
    graph = TopologicalSorter(imports)
    graph.prepare()

    # Emit C during the existing Lean pass, only for executable dependencies.
    @cache
    def closure(name):
        return {name}.union(*(closure(dep) for dep in imports[name]))

    native = set().union(*(closure(name) for name in executables))

    # Give long chains a head start while filling idle slots with independent proofs.
    @cache
    def depth(name):
        return 1 + max((depth(user) for user in imports if name in imports[user]), default=0)

    def link_executable(name):
        # Without its own main, leanc can pull in Lake's entry point and
        # exit successfully without running the checker.
        symbols = subprocess.check_output(["nm", "-g", "--defined-only", out / f"{name}.o"], text=True)
        # Mach-O names have an underscore in front.
        if not any(line.endswith((" T main", " T _main")) for line in symbols.splitlines()):
            raise ValueError(f"{name} did not define a main function")
        objects = [out / f"{n}.o" for n in sorted(closure(name))]
        subprocess.run(["leanc", "-o", out / name, *objects], check=True)

    ready = []
    # Other modules need only the .olean, so Clang runs when no module is ready.
    sources = []
    running = {}
    # On failure, join active compilers before the caller removes LEAN_PATH.
    with ThreadPoolExecutor(WORKERS) as pool:
        while graph.is_active() or sources or running:
            if graph.is_active():
                ready.extend(graph.get_ready())
                ready.sort(key=depth, reverse=True)
            while (ready or sources) and len(running) < WORKERS:
                if ready:
                    name = ready.pop(0)
                    running[pool.submit(compile_module, name, out, name in native)] = name
                else:
                    running[pool.submit(compile_object, sources.pop(0), out, level)] = None
            done, _ = wait(running, return_when=FIRST_COMPLETED)
            for task in done:
                task.result()
                if name := running.pop(task):
                    graph.done(name)
                    if name in native:
                        sources.append(name)

    link_workers = min(os.cpu_count() or 4, 4)
    with ThreadPoolExecutor(link_workers) as pool:
        list(pool.map(link_executable, dict.fromkeys(executables)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modules", nargs="+")
    parser.add_argument("--exe", action="append", default=[])
    parser.add_argument("--deps", action="store_true", help="also build transitive local imports")
    parser.add_argument("--opt", type=int, default=0, help="optimization level of the executables")
    args = parser.parse_args()
    build(args.modules, args.exe, args.deps, args.opt)
