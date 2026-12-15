#!/usr/bin/python3
"""Install a package's dependencies inside a corpus job root.

    install-deps.py CPV LOG

Runs `emerge --onlydeps` with binary packages preferred. When Portage stops
because a dependency needs different USE flags ("Change USE: +X"), the
suggested change is written to /etc/portage/package.use/corpus-deps and the
emerge is retried, up to MAX_ROUNDS times. Suggestions that Portage itself
marks as violating the package's constraints are not applied. Keyword
changes go through --autounmask-write. License changes are never made.
Exits with emerge's final status.

Known failures: when a dependency fails to build from source (configure,
compile or install phase), the failure is noted in FAILED_DIR under its
version and USE flags, taken from the job's dependency plan
(/corpus/records/plan.json, written by resolve-deps.py). A later job whose
plan builds the same version with the same USE flags, and does not already
have it installed, fails at once with a note naming the original failure,
instead of repeating a build that fails the same way (GHC 9.0.2 under
GCC 16 cost every Haskell package 15 minutes). Failures that may be
transient (killed compilers, internal compiler errors, timeouts) are not
noted. Jobs without a plan neither read nor write notes.
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
import sys

MAX_ROUNDS = 8
# Dependency installs only: skip Portage's per-merge work that cannot change
# what gets installed or built (filesystem syncs, ownership and config
# checks, binpkg logs, xattr copies, IPC and PID namespaces) and merge up to
# four packages at once. FEATURES is incremental, so make.conf's stay; the
# sandbox and network sandbox stay on for dependencies built from source.
# The target's own build keeps Portage's defaults.
LEAN_FEATURES = ("-merge-sync -protect-owned -config-protect-if-modified -binpkg-logs -xattr "
                 "-ipc-sandbox -pid-sandbox")
PKG_USE = "/etc/portage/package.use/corpus-deps"
FAILED_DIR = "/var/cache/binpkgs/corpus-known-failures"
PLAN = "/corpus/records/plan.json"
FAILED = re.compile(r"ERROR: (\S+?)::\S+ failed \((configure|compile|install|prepare) phase\)")
TRANSIENT = ("Killed signal terminated", "internal compiler error", "Terminated", "No space left")
SUGGESTION = re.compile(r"^- (\S+?)::\S+ \(Change USE: ([^)]*)\)", re.M)


def source_plan() -> dict[str, list[str]]:
    """Versions the plan builds from source, with their USE flags."""
    try:
        plan = json.load(open(PLAN))
    except (OSError, ValueError):
        return {}
    if plan.get("status") != 0:
        return {}
    return {p["cpv"]: p["use"] for p in plan["packages"] if p["type"] != "binary"}


def note_path(cpv: str, use: list[str]) -> str:
    key = hashlib.sha256(json.dumps([cpv, sorted(use)]).encode()).hexdigest()[:24]
    return os.path.join(FAILED_DIR, key)


def known_failure(planned: dict[str, list[str]]) -> str | None:
    for cpv, use in planned.items():
        if os.path.isdir(f"/var/db/pkg/{cpv}"):
            continue
        try:
            return open(note_path(cpv, use)).read()
        except OSError:
            pass
    return None


def note_failures(planned: dict[str, list[str]], out: str, target: str) -> None:
    if any(t in out for t in TRANSIENT):
        return
    for cpv, phase in set(FAILED.findall(out)):
        if cpv not in planned:
            continue
        os.makedirs(FAILED_DIR, exist_ok=True)
        tmp = note_path(cpv, planned[cpv]) + f".{os.getpid()}"
        with open(tmp, "w") as f:
            f.write(json.dumps({"cpv": cpv, "use": planned[cpv], "phase": phase, "first_job": target}) + "\n")
        os.replace(tmp, note_path(cpv, planned[cpv]))


def main() -> int:
    cpv, log_path = sys.argv[1], sys.argv[2]
    applied: dict[str, str] = {}
    status = 1
    planned = source_plan()
    with open(log_path, "w") as log:
        known = known_failure(planned)
        if known:
            log.write(f"### known dependency failure, not retried: {known}")
            return 1
        for round_no in range(1, MAX_ROUNDS + 1):
            log.write(f"### round {round_no}\n")
            log.flush()
            proc = subprocess.run(
                ["emerge", "--oneshot", "--onlydeps", "--usepkg", "--getbinpkg",
                 "--autounmask=y", "--autounmask-use=y", "--autounmask-license=n",
                 "--autounmask-keep-masks=y", "--autounmask-write=y",
                 "--autounmask-continue=y", "--jobs=4", f"={cpv}"],
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                env={**os.environ, "FEATURES": LEAN_FEATURES})
            out = proc.stdout.decode("utf-8", "replace")
            log.write(out)
            status = proc.returncode
            if status == 0:
                break
            note_failures(planned, out, cpv)
            new = {}
            for pkg, change in SUGGESTION.findall(out):
                if "violates" in change:
                    continue
                flags = [f.lstrip("+") for f in change.split(",")[0].split()]
                atom = f"={pkg}"
                if applied.get(atom) == " ".join(flags):
                    continue
                new[atom] = " ".join(flags)
            if not new:
                break
            applied.update(new)
            with open(PKG_USE, "w") as f:
                for atom, flags in sorted(applied.items()):
                    f.write(f"{atom} {flags}\n")
            log.write(f"### applied USE changes: {new}\n")
    return status


if __name__ == "__main__":
    sys.exit(main())
