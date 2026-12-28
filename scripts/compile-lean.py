"""Compile the selected proof modules from verification/ into a fresh LEAN_PATH.

Lean checks every module each time, unless BALD_LEAN_MODULES names a directory. Compiled
modules are then kept there by the content of their source and of all that it imports.
For executable dependencies the same cache keeps generated C alongside the module.
Only use this where something else checks the same modules without it.

On Linux the scheduler checks available memory before dispatching more Lean
processes. Set BALD_LEAN_MEMORY_MIB to reserve only part of the machine for
this build on any platform. This is an estimate, not a hard limit. A single
module always gets a turn even if its estimated cost exceeds the budget.

If BALD_LEAN_OBJECTS names a directory, the object files of the executables are kept
there by the content of their C code, which seldom changes.

Files without a use in three days are removed from both directories. Each run that adds
files appends their number to a file beside the directory, with the suffix .added."""

import argparse
import hashlib
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from functools import cache
from graphlib import TopologicalSorter
from heapq import heappop, heappush
from itertools import count
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time


# A concurrent Cargo build ends first, so use its CPU as well. More workers than
# this could run out of memory.
WORKERS = min(os.cpu_count() or 4, 4)
LEAN_BASE_MIB = 768
LEAN_LIBRARY_MIB = 1024
# These read whole files byte by byte, 20 times slower without optimization.
OPTIMIZED = {"CoreLinkSha"}


OPTIONS = ["-DwarningAsError=true"]
# Native builds already share the worker pool with Clang and the linker.
# Avoid a second full pool of Lean threads in each compiler process.
NATIVE_OPTIONS = [*OPTIONS, "-j1"]


# Lean uses multiple threads itself. Let a longer path get CPU first when
# several compilers contend, without leaving spare cores idle.
NICE = shutil.which("nice") if sys.platform == "linux" else None


def memory_budget(limit, meminfo=Path("/proc/meminfo"), cgroup=Path("/sys/fs/cgroup")):
    """Available MiB, allowing for other builds sharing a Linux container."""
    try:
        available = re.search(r"^MemAvailable:\s+(\d+)", meminfo.read_text(), re.M)
        if available:
            limit = min(limit, int(available[1]) // 1024)
    except OSError:
        pass
    # A container can see the host's MemAvailable. Discount reclaimable
    # file cache so reading the checkout does not throttle subsequent builds.
    try:
        bounds = [(cgroup / name).read_text().strip() for name in ("memory.max", "memory.high")]
        if finite := [int(value) for value in bounds if value != "max"]:
            current = int((cgroup / "memory.current").read_text())
            stats = dict(line.split() for line in (cgroup / "memory.stat").read_text().splitlines())
            limit = min(limit, (min(finite) - current + int(stats["inactive_file"])) // (1 << 20))
    except (OSError, ValueError, KeyError):
        pass
    return limit


def compile_module(name, out, native, background):
    options = NATIVE_OPTIONS if native else OPTIONS
    args = ["lean", *options, "-o", out / f"{name}.olean"]
    if background and NICE:
        args.insert(0, NICE)
    if native:
        args.extend(["-c", out / f"{name}.c"])
    subprocess.run([*args, f"{name}.lean"], check=True)


class Kept:
    """Files from earlier runs, by a key that covers all that they depend on."""

    def __init__(self, variable, kind, compiler=None):
        self.directory, self.kind, self.found, self.added = None, kind, 0, 0
        if os.environ.get(variable):
            self.directory = Path(os.environ[variable]).resolve()
            self.directory.mkdir(parents=True, exist_ok=True)
            self.compiler = compiler or (
                subprocess.check_output(["lean", "--version"]) + subprocess.check_output(["uname", "-m"])
            )

    @staticmethod
    def digest(key, paths):
        # Bind the complete ordered set to its input key, including both
        # members of native builds. Never infer integrity from timestamps.
        result = hashlib.sha256(key.encode())
        for path in paths:
            with path.open("rb") as file:
                result.update(hashlib.file_digest(file, "sha256").digest())
        return result.digest()

    def restore(self, targets, key):
        files = [self.directory / f"{key}{target.suffix}" for target in targets]
        manifest = self.directory / f"{key}.sha256"
        restored = []
        try:
            for kept, target in zip(files, targets):
                shutil.copyfile(kept, target)
                restored.append(target)
            # Check the private copies. A concurrent writer may already
            # have replaced or evicted any of the shared paths.
            with manifest.open("rb") as file:
                valid = self.digest(key, targets) == file.read(33)
        except FileNotFoundError as error:
            if error.filename not in {str(path) for path in [*files, manifest]}:
                raise
            valid = False
        if valid:
            for kept in [*files, manifest]:
                try:
                    os.utime(kept)
                except FileNotFoundError:
                    pass
            self.found += 1
            return True
        for target in restored:
            target.unlink()
        return False

    def make(self, targets, key, command):
        if self.restore(targets, key):
            return
        files = [self.directory / f"{key}{target.suffix}" for target in targets]
        manifest = self.directory / f"{key}.sha256"
        command()
        digest = self.digest(key, targets)
        # Publish the checksum last. Interrupted or interleaved publications
        # can cause a miss, but never authenticate a mixed pair.
        for kept, target in zip([*files, manifest], [*targets, None]):
            with tempfile.NamedTemporaryFile(dir=self.directory, delete=False) as file:
                partial = Path(file.name)
            try:
                if target is None:
                    partial.write_bytes(digest)
                else:
                    shutil.copyfile(target, partial)
                partial.replace(kept)
            finally:
                partial.unlink(missing_ok=True)
        self.added += 1

    def finish(self):
        if self.directory:
            cutoff = time.time() - 3 * 24 * 3600
            with os.scandir(self.directory) as entries:
                for entry in entries:
                    try:
                        if entry.stat().st_mtime < cutoff:
                            os.unlink(entry.path)
                    except FileNotFoundError:
                        # Another build published a temporary file or evicted it.
                        continue
            if self.added:
                with self.directory.with_suffix(".added").open("a") as file:
                    print(self.added, file=file)
            print(f"Compiled {self.added} {self.kind}, and found {self.found} from earlier runs", flush=True)


# Code that runs while Lean compiles a module can read files. `read_source` does not
# read the other forms of import.
CODE = re.compile(rb"\belab(?:_rules)?\b|_elab\b|include_(?:str|bin)\b|\brun_(?:cmd|elab|meta)\b|#eval")
OTHER_IMPORT = re.compile(rb"^\s*(?:(?:public|private|meta)\s+)+import\b|^\s*import\s+(?:all\b|\S+[ \t]+[^\s-])", re.M)


def import_prefix(source, keyword, newline):
    # Both patterns require a literal import. Keep the whole line after
    # the last one for module names, extra tokens and word boundaries.
    # A bare keyword can consume newlines via \s+, so scan to EOF then.
    last = source.rfind(keyword)
    if last < 0:
        return source[:0]
    start = last + len(keyword)
    end = source.find(newline, start)
    if end < 0 or not source[start:end].strip():
        return source
    return source[:end]


# Recognize only an unambiguous prefix, starting at byte zero. After
# the first command, prose such as "import following the TLS names" in
# DynVariantTlsReplay cannot introduce a dependency. Fall back to scanning
# everything for comments, modifiers or unfamiliar syntax in the header.
PLAIN_HEADER = re.compile(
    rb"(?:import[ \t]+(?!all\b)[A-Za-z_][A-Za-z_0-9]*[ \t]*\r?\n)+"
    rb"(?:open|namespace|def|theorem)[ \t]+"
)


def unknown(source):
    # Most modules contain no such code. Keep the multiline anchors out
    # of the alternation that would otherwise run at every byte.
    other = OTHER_IMPORT.search(import_prefix(source, b"import", b"\n"))
    if other and not PLAIN_HEADER.match(source):
        return other
    return (
        any(word in source for word in (b"elab", b"include_", b"run_", b"#eval"))
        and CODE.search(source)
    )


class Modules(Kept):
    """Compiled modules, by their source, all that they import, the compiler and its options."""

    def __init__(self):
        super().__init__("BALD_LEAN_MODULES", "modules")
        self.keys = {}
        self.sources = {}

    def imports(self, name):
        source, found = read_source(name)
        if self.directory:
            # Keep the full import set. Without --deps the graph omits local
            # prerequisites outside the build, but the key must cover them.
            self.sources[name] = source, found
        return found

    def key(self, name, native):
        """None if the module, or one that it imports, can depend on something else."""
        if name not in self.keys:
            source, found = self.sources.pop(name) if name in self.sources else read_source(name)
            others = [self.key(other, native) for other in sorted(found) if Path(f"{other}.lean").is_file()]
            options = NATIVE_OPTIONS if name in native else OPTIONS
            known = None not in others and not unknown(source)
            self.keys[name] = hashlib.sha256(b"\0".join(
                [self.compiler, *map(str.encode, [*options, name, *others]), source])).hexdigest() if known else None
        return self.keys[name]

    @staticmethod
    def entry(name, out, native, key):
        targets = [out / f"{name}.olean"]
        if native:
            # Keep -c builds separate from existing proof-only entries.
            key = f"native-{key}"
            targets.append(out / f"{name}.c")
        return targets, key

    def compile(self, name, out, native, key, background):
        def command():
            compile_module(name, out, native, background)
        if not key:
            command()
            return
        self.make(*self.entry(name, out, native, key), command)


class Objects(Kept):
    """Object files of generated C code, by its content, the compiler and its options."""

    def __init__(self, compiler=None):
        super().__init__("BALD_LEAN_OBJECTS", "object files", compiler)

    def compile(self, name, out, level):
        source = out / f"{name}.c"
        target = source.with_suffix(".o")
        level = max(level, 2) if name in OPTIMIZED else level

        def command():
            subprocess.run(["leanc", f"-O{level}", "-c", source, "-o", target], check=True)
        if not self.directory:
            command()
            return
        self.make([target], hashlib.sha256(b"\0".join(
            [self.compiler, str(level).encode(), source.read_bytes()])).hexdigest(), command)


def read_source(name):
    source = Path(f"{name}.lean").read_bytes()
    # Match text-mode universal newlines without changing the bytes hashed.
    text = source.decode().replace("\r\n", "\n").replace("\r", "\n")
    text = import_prefix(text, "import", "\n")
    return source, set(re.findall(r"^\s*import\s+(\w+)", text, re.MULTILINE))


def build(modules, executables, dependencies=False, level=0):
    out = Path(os.environ["LEAN_PATH"])
    # Local imports use one unqualified module per line. Lean itself
    # resolves library imports and rejects any missing prerequisites.
    compiled = Modules()
    pending = list(dict.fromkeys(modules + executables))
    names = set(pending)
    imports = {}
    library = set()
    while pending:
        name = pending.pop()
        found = compiled.imports(name)
        if "Lean" in found:
            library.add(name)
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
    users = {name: [] for name in imports}
    for name, deps in imports.items():
        for dep in deps:
            users[dep].append(name)

    @cache
    def priority(name):
        # Count one unit per Lean startup plus one per 8 KiB of source.
        # Depth alone can strand a large proof on a short branch at the end.
        cost = 1 + Path(f"{name}.lean").stat().st_size // 8192
        return cost + max(map(priority, users[name]), default=0)

    limit = int(os.environ.get("BALD_LEAN_MEMORY_MIB", sys.maxsize))

    largest = LEAN_BASE_MIB + len(imports) + (LEAN_LIBRARY_MIB if library else 0)

    def memory(name):
        # ELF args + reloc-scan: about 768 MiB RSS at startup and
        # 900-1000 MiB with ~200 local imports. Count shared imports
        # just once per process, including on diamond-shaped paths.
        # Importing Lean itself adds about 1 GiB for LinkEvaluate
        # and each downstream LinkArchive proof.
        local = closure(name)
        extra = 0 if library.isdisjoint(local) else LEAN_LIBRARY_MIB
        return LEAN_BASE_MIB + len(local) - 1 + extra

    def link_executable(name):
        # Without its own main, leanc can pull in Lake's entry point and
        # exit successfully without running the checker.
        symbols = subprocess.check_output(["nm", "-g", "--defined-only", out / f"{name}.o"], text=True)
        # Mach-O names have an underscore in front.
        if not any(line.endswith((" T main", " T _main")) for line in symbols.splitlines()):
            raise ValueError(f"{name} did not define a main function")
        objects = [out / f"{n}.o" for n in sorted(closure(name))]
        subprocess.run(["leanc", "-o", out / name, *objects], check=True)

    # Both caches use the same toolchain within this invocation.
    objects = Objects(compiled.compiler if compiled.directory else None)
    ready = []
    arrival = count()  # Preserve FIFO order among equal priorities.
    # Other modules need only the .olean, so Clang runs when no module is ready.
    sources = []
    pending_links = dict.fromkeys(executables)
    built_objects = set()
    object_tasks = {}
    running = {}
    warm = bool(compiled.directory)
    restoring = {}
    # On failure, join active compilers and linkers before the caller removes LEAN_PATH.
    with ThreadPoolExecutor(WORKERS) as pool:
        while graph.is_active() or sources or running or pending_links:
            if graph.is_active():
                for name in graph.get_ready():
                    heappush(ready, (-priority(name), next(arrival), name))
            # Restoring a module only copies files, so no compiler memory
            # probes are needed. After the first miss use normal admission
            # for the rest of the graph, including retries of failed restores.
            while warm and ready and len(running) < WORKERS:
                entry = ready[0]
                name = entry[2]
                key = compiled.key(name, native)
                if not key:
                    warm = False
                    break
                targets, key = compiled.entry(name, out, name in native, key)
                if not (compiled.directory / f"{key}.sha256").is_file():
                    warm = False
                    break
                heappop(ready)
                task = pool.submit(compiled.restore, targets, key)
                restoring[task] = entry
                running[task] = name
            # Reserve for simultaneous starts before their RSS is visible.
            # Reconsider deferred work on completion, never by polling.
            budget = memory_budget(limit) if ready and not warm else 0
            # Avoid materializing transitive sets on unconstrained proof builds.
            constrained = not warm and budget < WORKERS * largest
            reserved = sum(memory(n) for n in running.values() if n) if constrained else 0
            deferred = []
            while (ready or sources) and len(running) < WORKERS:
                if ready:
                    if running and budget - reserved < LEAN_BASE_MIB:
                        break
                    entry = heappop(ready)
                    name = entry[2]
                    cost = memory(name) if constrained else 0
                    if running and reserved + cost > budget:
                        deferred.append(entry)
                        continue
                    reserved += cost
                    key = compiled.key(name, native) if compiled.directory else None
                    background = any(n and priority(n) > priority(name) for n in running.values())
                    task = pool.submit(compiled.compile, name, out, name in native, key, background)
                    running[task] = name
                else:
                    name = sources.pop(0)
                    task = pool.submit(objects.compile, name, out, level)
                    object_tasks[task] = name
                    running[task] = None

            for entry in deferred:
                heappush(ready, entry)

            # Fill spare slots during long proof chains. graph.done only guarantees
            # the .olean, so wait for every object in the executable's closure.
            if len(running) < WORKERS:
                for name in list(pending_links):
                    if closure(name) <= built_objects:
                        running[pool.submit(link_executable, name)] = None
                        del pending_links[name]
                        if len(running) == WORKERS:
                            break
            done, _ = wait(running, return_when=FIRST_COMPLETED)
            for task in done:
                result = task.result()
                name = running.pop(task)
                if task in restoring:
                    entry = restoring.pop(task)
                    if not result:
                        warm = False
                        heappush(ready, entry)
                        continue
                if name:
                    graph.done(name)
                    if name in native:
                        sources.append(name)
                elif task in object_tasks:
                    built_objects.add(object_tasks.pop(task))

    objects.finish()
    compiled.finish()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modules", nargs="+")
    parser.add_argument("--exe", action="append", default=[])
    parser.add_argument("--deps", action="store_true", help="also build transitive local imports")
    parser.add_argument("--opt", type=int, default=0, help="optimization level of the executables")
    args = parser.parse_args()
    build(args.modules, args.exe, args.deps, args.opt)
