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
"""

from __future__ import annotations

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
SUGGESTION = re.compile(r"^- (\S+?)::\S+ \(Change USE: ([^)]*)\)", re.M)


def main() -> int:
    cpv, log_path = sys.argv[1], sys.argv[2]
    applied: dict[str, str] = {}
    status = 1
    with open(log_path, "w") as log:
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
