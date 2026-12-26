#!/usr/bin/env python3
"""Compile a list of Lean modules in parallel, respecting local `import` edges."""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import CycleError, TopologicalSorter
from heapq import heappop, heappush
from pathlib import Path
import re
import subprocess
import sys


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


def build_one(lean: str, flags: list[str], mod: str) -> tuple[str, int, str]:
    cmd = [lean, *flags, "-o", f"{mod}.olean", f"{mod}.lean"]
    proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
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
        mod_deps = set()
        for imp in imports(text):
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

    graph = TopologicalSorter(deps)
    graph.prepare()
    # Separate heaps let ordinary work bypass any number of blocked heavy jobs.
    light_ready = []
    heavy_ready = []
    heavy_busy = False
    outputs: dict[str, str] = {}
    failures = {}

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        in_flight = {}
        while graph.is_active():
            for mod in graph.get_ready():
                queue = heavy_ready if mod in heavy else light_ready
                heappush(queue, (-critical[mod], position[mod], mod))
            while len(in_flight) < jobs and not failures:
                if heavy_ready and not heavy_busy and (not light_ready or heavy_ready[0] < light_ready[0]):
                    _, _, mod = heappop(heavy_ready)
                    heavy_busy = True
                elif light_ready:
                    _, _, mod = heappop(light_ready)
                else:
                    break
                fut = pool.submit(build_one, args.lean, args.flag, mod)
                in_flight[fut] = mod
            if not in_flight:
                break
            done, _ = wait(in_flight, return_when=FIRST_COMPLETED)
            for fut in done:
                mod = in_flight.pop(fut)
                if mod in heavy:
                    heavy_busy = False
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
