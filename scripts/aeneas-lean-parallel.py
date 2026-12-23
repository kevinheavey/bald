#!/usr/bin/env python3
"""Compile a list of Lean modules in parallel, respecting local `import` edges."""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import CycleError, TopologicalSorter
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
    deps: dict[str, set[str]] = {}
    dependents: dict[str, list[str]] = {m: [] for m in modules}

    for mod in modules:
        text = Path(f"{mod}.lean").read_text(encoding="utf-8")
        mod_deps = set()
        for imp in IMPORT_RE.findall(text):
            target = by_key.get(imp)
            if target is not None and target != mod:
                mod_deps.add(target)
        deps[mod] = mod_deps
        for dep in mod_deps:
            dependents[dep].append(mod)

    # Traverse the reverse graph so every user has a depth before its imports.
    # Start the longest chains first and fill idle slots with independent work.
    depth: dict[str, int] = {}
    try:
        for mod in TopologicalSorter(dependents).static_order():
            depth[mod] = 1 + max((depth[user] for user in dependents[mod]), default=0)
    except CycleError as error:
        sys.stderr.write(f"aeneas-lean-parallel: dependency cycle among {error.args[1]}\n")
        return 1

    graph = TopologicalSorter(deps)
    graph.prepare()
    ready = []
    outputs: dict[str, str] = {}
    failed = False

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        in_flight = {}
        while graph.is_active():
            ready.extend(graph.get_ready())
            ready.sort(key=depth.__getitem__, reverse=True)
            while len(in_flight) < jobs and not failed:
                busy = not heavy.isdisjoint(in_flight.values())
                mod = next((m for m in ready if not (busy and m in heavy)), None)
                if mod is None:
                    break
                ready.remove(mod)
                fut = pool.submit(build_one, args.lean, args.flag, mod)
                in_flight[fut] = mod
            if not in_flight:
                break
            done, _ = wait(in_flight, return_when=FIRST_COMPLETED)
            for fut in done:
                in_flight.pop(fut)
                mod, rc, out = fut.result()
                outputs[mod] = out
                if rc != 0:
                    failed = True
                    sys.stderr.write(f"lean failed for {mod}.lean (exit {rc}):\n{out}")
                else:
                    graph.done(mod)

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

    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main())
