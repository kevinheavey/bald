#!/usr/bin/env python3
r"""Classify explicit local worker refs by ancestry only. No fetch, merge or verification.

Example (use already fetched refs or commit IDs):
  scripts/rollup-triage.py --main MAIN_SHA --blocked BAD_SHA --held topic \
      --prefer fast worker fast topic

Merged tips and blockers already in main are reported as integrated. Otherwise
a block or hold follows every parent path, including through merges. Only a
single-parent commit directly on main or any of its ancestors is independent.
Review all other unblocked history. Preferred independent tips come first in
preference order, then other independent tips in input order, then the rest.
All inputs must resolve locally in a complete history. Git without
--no-lazy-fetch requires a checkout without partial clone or promisor
configuration. Exit 0 means the report completed.
Check evidence, conflicts and required gates separately.
"""

import argparse
import os
import subprocess


# Deny all transports even if configuration changes after the capability check.
LOCAL_ENV = {**os.environ, "GIT_ALLOW_PROTOCOL": ""}


def local_git():
    command = ["git", "--no-replace-objects"]
    probe = subprocess.run([*command, "--no-lazy-fetch", "--version"], env=LOCAL_ENV, capture_output=True)
    if probe.returncode == 0:
        return [*command, "--no-lazy-fetch"]

    # Git 2.43 lacks the switch. Check effective config (including includes)
    # before resolving any objects. Only exit 1 means no matching keys.
    keys = r"^(extensions\.partialclone|remote\..*\.(promisor|partialclonefilter))$"
    config = subprocess.run([*command, "config", "--name-only", "--get-regexp", keys],
                            env=LOCAL_ENV, capture_output=True)
    if config.returncode == 0:
        raise SystemExit("partial or promisor configuration requires Git with --no-lazy-fetch")
    if config.returncode != 1 or config.stderr:
        raise SystemExit("cannot rule out partial or promisor configuration")
    return command


def git(command, *args):
    try:
        return subprocess.check_output([*command, *args], env=LOCAL_ENV, text=True).strip()
    except subprocess.CalledProcessError:
        raise SystemExit("cannot read commit graph") from None


def classify(command, main, tips, stops):
    """Walk the union of outstanding histories once, parents before children."""
    graph = git(command, "rev-list", "--reverse", "--topo-order", "--parents", *tips, "--not", main)
    blockers = {}
    status = {}
    for line in graph.splitlines():
        commit, *parents = line.split()
        inherited = {commit} & stops
        for parent in parents:
            inherited.update(blockers.get(parent, ()))
        blockers[commit] = inherited
        if inherited:
            status[commit] = "blocked"
        elif len(parents) == 1 and parents[0] not in blockers:
            # The only omitted parents are reachable from the pinned main.
            status[commit] = "independent"
        else:
            status[commit] = "review"
    return status, blockers


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--main", required=True, help="pinned main commit")
    parser.add_argument("--blocked", action="append", default=[], metavar="COMMIT", help="block ancestry (repeatable)")
    parser.add_argument("--held", action="append", default=[], metavar="TIP", help="hold tip and descendants (repeatable)")
    parser.add_argument("--prefer", action="append", default=[], metavar="TIP", help="prioritize if independent (repeatable)")
    parser.add_argument("workers", nargs="+", metavar="WORKER", help="worker refs or IDs to report")
    args = parser.parse_args()

    command = local_git()
    if git(command, "rev-parse", "--is-shallow-repository") != "false":
        parser.error("complete history required")
    refs = [args.main, *args.workers, *args.blocked, *args.held, *args.prefer]
    ids = {}
    for ref in dict.fromkeys(refs):
        if ":" in ref or not ref:
            parser.error(f"expected a ref or commit ID: {ref!r}")
        # Git can warn about an ambiguous short name and still return success.
        result = subprocess.run(
            [*command, "-c", "core.warnAmbiguousRefs=true",
             "rev-parse", "--verify", "--end-of-options", f"{ref}^{{commit}}"],
            env=LOCAL_ENV, capture_output=True, text=True,
        )
        if result.returncode or result.stderr:
            parser.error(f"cannot resolve {ref!r}: {result.stderr.strip()}")
        ids[ref] = result.stdout.strip()

    tips = {ids[name] for name in args.workers}
    preferred = list(dict.fromkeys(ids[name] for name in args.prefer))
    if not tips.issuperset(preferred):
        parser.error("--prefer must identify a listed worker")
    stops = [("blocked", name) for name in args.blocked] + [("held", name) for name in args.held]
    base = ids[args.main]
    stop_ids = {ids[name] for _, name in stops}
    status, blockers = classify(command, base, sorted(tips | stop_ids), stop_ids)

    print(f"main {base} (ancestry only, verification unchecked)")
    for kind, name in stops:
        if ids[name] not in status:
            print(f"integrated {kind} {name} {ids[name]}")

    def priority(name):
        tip = ids[name]
        if status.get(tip) != "independent":
            return len(preferred) + 1
        return preferred.index(tip) if tip in preferred else len(preferred)

    for name in sorted(args.workers, key=priority):
        tip = ids[name]
        label = status.get(tip, "merged")
        if label == "independent" and tip in preferred:
            label += " preferred"
        causes = [f"{kind}={ref}@{ids[ref]}" for kind, ref in stops if ids[ref] in blockers.get(tip, ())]
        print(label, name, tip, *causes)


if __name__ == "__main__":
    main()
