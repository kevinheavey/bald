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

import fcntl
import hashlib
import json
import os
import re
import subprocess
import sys
import time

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
# One lock per (version, USE) built from source. Jobs running at once would
# otherwise each compile the same dependency (rocBLAS nine times over); with
# buildpkg on, the first to finish leaves a binary package the others use.
BUILDING_DIR = "/var/cache/binpkgs/corpus-building"
MAX_WAIT = 10 * 3600
# Binary packages resolve-deps.py found built against USE this configuration
# lacks (the job's copy of its env/): build those from source here too, or
# emerge picks the binaries again and fails as the planner first did.
USEPKG_EXCLUDE = "/etc/portage/env/corpus-usepkg-exclude"
# (version, USE) pairs a corpus job built from source here: its binary
# package was built against this configuration, so a later job's exclusion
# of that package (meant for the binhost's binary) is lifted, instead of
# every job compiling webkit-gtk or qttools again in turn behind the lock.
BUILT_DIR = "/var/cache/binpkgs/corpus-built"
TARGET = ""  # the job's package, set in main()
FAILED = re.compile(r"ERROR: (\S+?)::\S+ failed \((configure|compile|install|prepare) phase\)")
TRANSIENT = ("Killed signal terminated", "internal compiler error", "Terminated", "No space left")
UNMET = re.compile(r"has unmet requirements\.\n- (\S+?)::\S+ USE=", re.M)
SUGGESTION = re.compile(r"^- (\S+?)::\S+ \(Change USE: ([^)]*)\)", re.M)


def required_use_fix(cpv: str, wanted: dict[str, bool]) -> dict[str, bool] | None:
    """resolve-deps.py's REQUIRED_USE solver (installed beside this script)."""
    import importlib.util
    spec = importlib.util.spec_from_file_location(
        "resolve_deps", os.path.join(os.path.dirname(os.path.abspath(__file__)), "resolve-deps.py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.required_use_fix(cpv, wanted)


def use_block(out: str) -> list[str]:
    """Atom lines of autounmask's "USE changes are necessary" block."""
    lines, inside = [], False
    for line in out.splitlines():
        if line.startswith("The following USE changes are necessary to proceed:"):
            inside = True
            continue
        if inside:
            if not line.strip():
                if lines:
                    inside = False
                continue
            if line.startswith((" (see", "#")):
                continue
            if re.match(r"^[<>=~]*[\w+-]+/\S+ ", line):
                lines.append(line.strip())
            else:
                inside = False
    return lines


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
        # Later attempts only log "known failure", so keep the build log's
        # end beside the note: the job's own logs are gone by then.
        try:
            with open(f"/var/tmp/portage/{cpv}/temp/build.log", "rb") as src:
                src.seek(0, os.SEEK_END)
                src.seek(max(0, src.tell() - 200_000))
                tail = src.read()
            with open(note_path(cpv, planned[cpv]) + ".log", "wb") as dst:
                dst.write(tail)
        except OSError:
            pass


def lock_sources(planned: dict[str, list[str]], log) -> list[int]:
    """Lock every package the plan builds from source, all or none: a job
    never waits while holding a lock, so jobs cannot deadlock. Waits while
    another job builds one of them (up to MAX_WAIT, then builds anyway)."""
    os.makedirs(BUILDING_DIR, exist_ok=True)
    paths = sorted({os.path.join(BUILDING_DIR, os.path.basename(note_path(c, u))) for c, u in planned.items()
                    if not os.path.isdir(f"/var/db/pkg/{c}") and not os.path.exists(built_path(c, u))})
    names = {os.path.join(BUILDING_DIR, os.path.basename(note_path(c, u))): c for c, u in planned.items()}
    start = time.time()
    waiting_for = None
    while True:
        # A package another job finished meanwhile needs no lock: this job
        # installs its binary package.
        paths = [p for p in paths if not os.path.exists(os.path.join(BUILT_DIR, os.path.basename(p)))]
        fds: list[int] = []
        busy = None
        for path in paths:
            fd = os.open(path, os.O_CREAT | os.O_RDWR, 0o666)
            try:
                fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                os.close(fd)
                busy = path
                break
            fds.append(fd)
        if busy is None:
            if waiting_for:
                log.write(f"### waited {time.time() - start:.0f}s for dependencies other jobs were building\n")
            return fds
        for fd in fds:
            os.close(fd)
        if names.get(busy) != waiting_for:
            waiting_for = names.get(busy)
            log.write(f"### waiting: another job is building {waiting_for}\n")
            log.flush()
        if time.time() - start > MAX_WAIT:
            log.write("### waited too long; building anyway\n")
            return []
        time.sleep(60)


def package_key(cpv: str) -> str:
    try:
        from portage.versions import cpv_getkey
        return cpv_getkey(cpv) or cpv
    except ImportError:
        return re.sub(r"-[0-9][^/]*$", "", cpv)


def built_path(cpv: str, use: list[str]) -> str:
    return os.path.join(BUILT_DIR, os.path.basename(note_path(cpv, use)))


def note_built(planned: dict[str, list[str]], applied: dict[str, str]) -> None:
    """Record planned source builds now installed with the planned USE."""
    os.makedirs(BUILT_DIR, exist_ok=True)
    for cpv, use in planned.items():
        if f"={cpv}" not in applied and os.path.isdir(f"/var/db/pkg/{cpv}"):
            path = built_path(cpv, use)
            if not os.path.exists(path):
                open(path, "a").close()


def usepkg_exclude(planned: dict[str, list[str]], relax: bool, log) -> tuple[list[str], bool]:
    try:
        names = open(USEPKG_EXCLUDE).read().split()
    except OSError:
        names = []
    # The target itself, as resolve-deps.py plans it: from source, so its
    # build-time dependencies are installed.
    names.append(package_key(TARGET))
    lifted: list[str] = []
    if relax:
        by_key: dict[str, list[str]] = {}
        for cpv in planned:
            by_key.setdefault(package_key(cpv), []).append(cpv)
        lifted = [n for n in names if by_key.get(n)
                  and all(os.path.exists(built_path(c, planned[c])) for c in by_key[n])]
        if lifted:
            log.write(f"### using corpus-built binary packages of: {' '.join(lifted)}\n")
            names = [n for n in names if n not in lifted]
    return ([f"--usepkg-exclude={' '.join(names)}"] if names else []), bool(lifted)


def main() -> int:
    global TARGET
    cpv, log_path = sys.argv[1], sys.argv[2]
    TARGET = cpv
    applied: dict[str, str] = {}
    status = 1
    planned = source_plan()
    with open(log_path, "w") as log:
        locks = lock_sources(planned, log)  # noqa: F841 - held until exit
        known = known_failure(planned)
        if known:
            log.write(f"### known dependency failure, not retried: {known}")
            return 1
        relax = True
        for round_no in range(1, MAX_ROUNDS + 1):
            log.write(f"### round {round_no}\n")
            exclude, lifted = usepkg_exclude(planned, relax, log)
            log.flush()
            proc = subprocess.run(
                ["emerge", "--oneshot", "--onlydeps", "--usepkg", "--getbinpkg",
                 "--autounmask=y", "--autounmask-use=y", "--autounmask-license=n",
                 "--autounmask-keep-masks=y", "--autounmask-write=y",
                 "--autounmask-continue=y", "--jobs=4", *exclude, f"={cpv}"],
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                env={**os.environ, "FEATURES": LEAN_FEATURES})
            out = proc.stdout.decode("utf-8", "replace")
            log.write(out)
            status = proc.returncode
            note_built(planned, applied)
            if status == 0:
                break
            note_failures(planned, out, cpv)
            if lifted:
                # A lifted exclusion may be what failed: retry as planned.
                relax = False
                log.write("### retrying with the full usepkg exclusion\n")
                continue
            new = {}
            # Autounmask's own block ("=cat/pkg-1 flag"): its write lands in
            # a CONFIG_PROTECTed file and is not used, so apply it here.
            for line in use_block(out):
                atom, _, flags = line.partition(" ")
                if flags and applied.get(atom) != flags:
                    new[atom] = flags
            # "The ebuild selected to satisfy X has unmet requirements" names
            # the cpv whose REQUIRED_USE fails as configured: solve it.
            for pkg in UNMET.findall(out):
                fix = required_use_fix(pkg, {})
                if fix:
                    flags = " ".join(f if on else f"-{f}" for f, on in sorted(fix.items()))
                    if flags and applied.get(f"={pkg}") != flags:
                        new[f"={pkg}"] = flags
            for pkg, change in SUGGESTION.findall(out):
                flags = [f.lstrip("+") for f in change.split(",")[0].split()]
                if "violates" in change:
                    # Add what the package's REQUIRED_USE then needs too
                    # (qttools[designer] needs qml and widgets).
                    fix = required_use_fix(pkg, {f.lstrip("-"): not f.startswith("-") for f in flags})
                    if not fix:
                        continue
                    flags = [f if on else f"-{f}" for f, on in fix.items()]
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
