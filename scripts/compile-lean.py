"""Compile the selected proof modules from verification/ into a fresh LEAN_PATH.

Lean checks every module each time. If BALD_LEAN_OBJECTS names a directory, the
object files of the executables are kept there by the content of their C code,
which seldom changes. Files without a use in three days are removed from it. Each
run that adds files appends their number to a file beside it, with the suffix .added."""

import argparse
import hashlib
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from functools import cache
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import shutil
import subprocess
import time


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


class Objects:
    """Object files of generated C code, by its content, the compiler and its options."""

    def __init__(self, directory):
        self.directory, self.found, self.added = directory, 0, 0
        if directory:
            directory.mkdir(parents=True, exist_ok=True)
            self.compiler = subprocess.check_output(["lean", "--version"]) + subprocess.check_output(["uname", "-m"])

    def compile(self, name, out, level):
        source = out / f"{name}.c"
        target = source.with_suffix(".o")
        level = max(level, 2) if name in OPTIMIZED else level
        command = ["leanc", f"-O{level}", "-c", source, "-o", target]
        if not self.directory:
            subprocess.run(command, check=True)
            return
        key = hashlib.sha256(b"\0".join([self.compiler, str(level).encode(), source.read_bytes()])).hexdigest()
        kept = self.directory / f"{key}.o"
        if kept.exists():
            shutil.copyfile(kept, target)
            kept.touch()
            self.found += 1
            return
        subprocess.run(command, check=True)
        # A reader must not see half of a file.
        partial = self.directory / f"{name}.{os.getpid()}"
        shutil.copyfile(target, partial)
        partial.replace(kept)
        self.added += 1

    def finish(self):
        if self.directory:
            for path in self.directory.iterdir():
                if path.stat().st_mtime < time.time() - 3 * 24 * 3600:
                    path.unlink()
            if self.added:
                with self.directory.with_suffix(".added").open("a") as file:
                    print(self.added, file=file)
            print(f"Compiled {self.added} object files, and found {self.found} from earlier runs", flush=True)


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

    objects = Objects(Path(os.environ["BALD_LEAN_OBJECTS"]).resolve() if os.environ.get("BALD_LEAN_OBJECTS") else None)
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
                    running[pool.submit(objects.compile, sources.pop(0), out, level)] = None
            done, _ = wait(running, return_when=FIRST_COMPLETED)
            for task in done:
                task.result()
                if name := running.pop(task):
                    graph.done(name)
                    if name in native:
                        sources.append(name)

    objects.finish()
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
