#!/usr/bin/env python3
"""Compile a list of Lean modules in parallel, respecting local `import` edges.

BALD_LEAN_MEMORY_MIB caps estimated concurrent MiB. One oversized
module can always run alone. Linux launchers in check-aeneas.sh share
the budget via their temporary LEAN_PATH tree. By default use at most
three quarters of host or cgroup capacity on Linux.
"""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from contextlib import contextmanager
from graphlib import CycleError, TopologicalSorter
from heapq import heappop, heappush
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

if sys.platform == "linux":
    import fcntl


IMPORT_RE = re.compile(r"^[ \t]*(?:public[ \t]+)?(?:meta[ \t]+)?import[ \t]+([A-Za-z0-9_.]+)", re.M)


def parse_args():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", required=True, help="Path to the lean executable")
    parser.add_argument("--jobs", type=int, default=3, help="Maximum concurrent lean processes")
    parser.add_argument("--log", help="Append per-module stdout/stderr to this file in input order")
    parser.add_argument("--flag", action="append", default=[], help="Extra flag passed to lean (repeatable)")
    parser.add_argument("--heavy", action="append", default=[], metavar="MODULE",
                        help="Never run two of these at once: each needs several GB (repeatable)")
    parser.add_argument("modules", nargs="+", help="Module names (without .lean, e.g. Foo or Dir/Bar)")
    return parser.parse_args()


def module_key(mod: str) -> str:
    return mod.replace("/", ".")


def imports(text: str):
    # Translated modules can have very large bodies. Let str.find skip over
    # them in C, then check the full line prefix only on candidate lines.
    # Keep scanning past declarations, as the old multiline regexp did.
    start = 0
    while (pos := text.find("import", start)) != -1:
        line = text.rfind("\n", 0, pos) + 1
        if match := IMPORT_RE.match(text, line):
            yield match[1]
        end = text.find("\n", pos)
        if end == -1:
            break
        start = end + 1


def memory_limit():
    """Leave room for extraction, direct Lean calls and the reference build."""
    try:
        limit = int(os.environ.get("BALD_LEAN_MEMORY_MIB", sys.maxsize))
    except ValueError:
        raise SystemExit("aeneas-lean-parallel: BALD_LEAN_MEMORY_MIB must be an integer") from None
    if sys.platform == "linux":
        try:
            total = os.sysconf("SC_PHYS_PAGES") * os.sysconf("SC_PAGE_SIZE")
            limit = min(limit, total * 3 // (4 << 20))
        except (OSError, ValueError):
            pass
        for name in ("memory.max", "memory.high"):
            try:
                with open("/sys/fs/cgroup/" + name) as stream:
                    limit = min(limit, int(stream.read()) * 3 // (4 << 20))
            except (OSError, ValueError):
                pass
    return max(1, limit)


def build_directory():
    # check-aeneas.sh sets LEAN_PATH to out, or to a stage directory
    # followed by out or out/reference. Never coordinate via library paths.
    paths = os.environ.get("LEAN_PATH", "").split(os.pathsep)
    here = Path(".").resolve()
    if not paths[0] or Path(paths[0]).resolve() != here:
        return None
    for path in paths[1:]:
        if path and Path(path).resolve() in (here.parent, here.parent / "reference"):
            return here.parent
    return here


class Budget:
    """One locked file per live compiler in a temporary build tree.

    The directory lock covers only admission. The child inherits its own
    lease so even SIGKILL of the launcher cannot free a running job's share.
    Unlocked files left by crashes are discarded on the next scan.
    """

    def __init__(self):
        self.limit = memory_limit()
        self.directory = None
        self.ticket = None
        self.stamp = None
        if sys.platform == "linux" and (root := build_directory()):
            self.directory = root / ".aeneas-memory"
            self.directory.mkdir(exist_ok=True)

    def lease(self, value):
        if not self.directory:
            return None
        lease = tempfile.NamedTemporaryFile(dir=self.directory, prefix=f"lease_{value}_", delete=False)
        fcntl.flock(lease, fcntl.LOCK_EX)
        return lease

    def live(self):
        for path in self.directory.glob("lease_*"):
            match = re.fullmatch(r"lease_(-?\d+)_\w+", path.name)
            if not match or path.is_symlink() or not path.is_file():
                continue
            try:
                with path.open("rb") as file:
                    try:
                        fcntl.flock(file, fcntl.LOCK_EX | fcntl.LOCK_NB)
                    except BlockingIOError:
                        yield int(match[1])
                    else:
                        path.unlink()
            except FileNotFoundError:
                pass  # finished between listing and opening

    def waiting(self, idle):
        if idle and self.directory:
            if not self.ticket:
                self.stamp = -time.monotonic_ns()
                self.ticket = self.lease(self.stamp)
            return
        if self.ticket:
            release(self.ticket)
            self.ticket = None
        self.stamp = None

    @contextmanager
    def admission(self, local):
        if not self.directory:
            yield local
            return
        fd = os.open(self.directory, os.O_RDONLY)
        try:
            fcntl.flock(fd, fcntl.LOCK_EX)
            # Give smaller jobs a chance to backfill. After a second let
            # the oldest idle launcher drain capacity for its first job.
            active = list(self.live())
            oldest = max((n for n in active if n < 0), default=None)
            if oldest and oldest != self.stamp and time.monotonic_ns() + oldest >= 10**9:
                yield None
            else:
                yield sum(n for n in active if n > 0)
        finally:
            os.close(fd)


def release(lease):
    if lease:
        with lease:
            os.unlink(lease.name)


def build_one(lean: str, flags: list[str], mod: str, lease=None) -> tuple[str, int, str]:
    cmd = [lean, *flags, "-o", f"{mod}.olean", f"{mod}.lean"]
    try:
        proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                              pass_fds=(lease.fileno(),) if lease else ())
    finally:
        release(lease)
    return mod, proc.returncode, proc.stdout


def main() -> int:
    args = parse_args()
    modules = args.modules
    jobs = max(1, args.jobs)

    heavy = set(args.heavy)
    if unknown := heavy - set(modules):
        sys.stderr.write(f"aeneas-lean-parallel: --heavy names no listed module: {sorted(unknown)}\n")
        return 1

    by_key = {module_key(m): m for m in modules}
    position = {m: i for i, m in enumerate(modules)}
    cost = {}
    memory = {}
    control_users = set()
    deps: dict[str, set[str]] = {}
    dependents: dict[str, list[str]] = {m: [] for m in modules}

    for mod in modules:
        text = Path(f"{mod}.lean").read_text(encoding="utf-8")
        # Lean pays a startup/import cost even for tiny files. Use source
        # length as a proxy for elaboration work beyond that fixed cost.
        # Aeneas control tables are mostly literal block data. In the ELF
        # driver batch even 400 KB tables took less time than 100 KB of
        # proofs. Discount their variable cost so they don't delay the
        # proof chain, but still start larger tables before smaller ones.
        size = len(text)
        if text.startswith("-- Normal control flow extracted by Aeneas from Charon ULLBC."):
            size //= 8
        cost[mod] = 4096 + size
        # ControlChunks is tiny but imports Lean. Its downstream proofs
        # also map that library. Full translations import Aeneas and its
        # tactics, unlike the standalone Aeneas.Control tables.
        memory[mod] = 768
        mod_deps = set()
        for imp in imports(text):
            if imp == "Aeneas" or imp.startswith("Aeneas.Std"):
                memory[mod] = 4096
            elif imp == "Lean" or imp.startswith("Lean."):
                memory[mod] = max(memory[mod], 1792)
            elif imp.startswith("Control_bald_"):
                control_users.add(mod)
            target = by_key.get(imp)
            if target is not None and target != mod:
                mod_deps.add(target)
        deps[mod] = mod_deps
        for dep in mod_deps:
            dependents[dep].append(mod)

    # Traverse the reverse graph so every user has a cost before its imports.
    # Start the most expensive paths first and fill idle slots with independent work.
    critical: dict[str, int] = {}
    try:
        for mod in TopologicalSorter(dependents).static_order():
            critical[mod] = cost[mod] + max((critical[user] for user in dependents[mod]), default=0)
    except CycleError as error:
        sys.stderr.write(f"aeneas-lean-parallel: dependency cycle among {error.args[1]}\n")
        return 1

    for mod in reversed(critical):
        for dep in deps[mod]:
            memory[mod] = max(memory[mod], memory[dep])
        # Global record proofs combining Lean and translated control
        # graphs can need about 4 GiB (check-aeneas.sh global_record_inputs).
        if mod in control_users and memory[mod] >= 1792:
            memory[mod] = 4096
    for mod in heavy:
        memory[mod] = 4096

    graph = TopologicalSorter(deps)
    graph.prepare()
    # At most one heap per memory class and heavy flag. Compare only
    # eligible heads, retaining critical path priority and input tie breaks.
    ready = {}
    outputs: dict[str, str] = {}
    failures = {}
    budget = Budget()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        in_flight = {}
        while graph.is_active():
            for mod in graph.get_ready():
                queue = ready.setdefault((memory[mod], mod in heavy), [])
                heappush(queue, (-critical[mod], position[mod], mod))
            if ready and not failures:
                running = in_flight.values()
                heavy_busy = not heavy.isdisjoint(running)
                with budget.admission(sum(memory[m] for m in running)) as used:
                    while used is not None and len(in_flight) < jobs:
                        eligible = (queue for (size, exclusive), queue in ready.items()
                                    if not (heavy_busy and exclusive)
                                    and (not used or used + size <= budget.limit))
                        queue = min(eligible, key=lambda q: q[0], default=None)
                        if not queue:
                            break
                        _, _, mod = heappop(queue)
                        if not queue:
                            del ready[memory[mod], mod in heavy]
                        lease = budget.lease(memory[mod])
                        fut = pool.submit(build_one, args.lean, args.flag, mod, lease)
                        in_flight[fut] = mod
                        used += memory[mod]
                        heavy_busy |= mod in heavy
                    budget.waiting(not in_flight)
            if not in_flight:
                if failures:
                    break
                time.sleep(.05)
                continue
            # Other launchers can release capacity before our next completion.
            retry = budget.directory and ready and len(in_flight) < jobs and not failures
            done, _ = wait(in_flight, timeout=.1 if retry else None, return_when=FIRST_COMPLETED)
            for fut in done:
                mod = in_flight.pop(fut)
                try:
                    _, rc, out = fut.result()
                except OSError as error:
                    failures[mod] = f"cannot run lean for {mod}.lean: {error}\n"
                    continue
                outputs[mod] = out
                if rc != 0:
                    failures[mod] = f"lean failed for {mod}.lean (exit {rc}):\n{out}"
                else:
                    graph.done(mod)

    for mod in modules:
        if mod in failures:
            sys.stderr.write(failures[mod])

    log_file = open(args.log, "a", encoding="utf-8") if args.log else None
    try:
        for mod in modules:
            out = outputs.get(mod)
            if out:
                sys.stdout.write(out)
                if log_file is not None:
                    log_file.write(out)
        sys.stdout.flush()
    finally:
        if log_file is not None:
            log_file.close()

    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
