#!/usr/bin/env python3
"""Build selected Gentoo packages in disposable overlay roots and capture links.

Each package gets an overlayfs root over the pinned base, runs
build-one.sh under systemd-nspawn and leaves its records in
RESULTS/pkgs/<category>__<package>/. Finished packages are skipped, so the run
can be interrupted and resumed. Run it inside a memory-limited scope, e.g.

    systemd-run --user --scope -p MemoryMax=200G \
        scripts/gentoo-corpus/run-builds.py --sample 300 --workers 12
"""

from __future__ import annotations

import argparse
import json
import os
import random
import re
import shutil
import subprocess
import sys
import threading
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

import dep_layers

HERE = Path(__file__).resolve().parent
IN_ROOT_FILES = {
    "ld-capture.py": "ld-capture",
    "build-one.sh": "build-one.sh",
    "rebuild-one.sh": "rebuild-one.sh",
    "wrap-linkers.sh": "wrap-linkers.sh",
    "collect.py": "collect.py",
    "select-packages.py": "select-packages.py",
    "install-deps.py": "install-deps.py",
    "resolve-deps.py": "resolve-deps.py",
    "test-one.sh": "test-one.sh",
    "as-capture.py": "as-capture/as",
}
# Set in main() with --layers: the dependency layer cache and base packages.
STORE = None
BASE_KEYS: set = set()
LOCK = threading.Lock()
PRUNE_LOCK = threading.Lock()


def log(results: Path, msg: str) -> None:
    line = f"{time.strftime('%Y-%m-%dT%H:%M:%S')} {msg}"
    with LOCK:
        print(line, flush=True)
        with open(results / "progress.log", "a") as f:
            f.write(line + "\n")


# Jobs run in a user namespace: container root is host uid USERNS_BASE, an
# unprivileged user, so a build that escapes systemd-nspawn is not host root.
# Their root trees (BASE_DIR, dependency layers, job upper dirs) are owned by
# the shifted IDs (shift-owner.py); the shared bind mounts are ID-mapped, so
# files there keep host IDs.
USERNS_BASE = 0x60000000
BASE_DIR = "base-userns"


def shift_owner(*trees: Path) -> None:
    """Shift host-owned entries under `trees` into the job's ID range."""
    subprocess.run([sys.executable, str(HERE / "shift-owner.py"), str(USERNS_BASE), *map(str, trees)],
                   check=True, stdout=subprocess.DEVNULL)


# Linkers a compiler driver can reach without passing through GCC's libexec
# directory or /usr/local/bin, where the shim was first installed: clang runs
# the ld.lld beside itself for -fuse-ld=lld, and finds GNU ld in the GCC
# installation's <triple>/bin otherwise. Both escaped capture before
# 2026-12-17 (Firefox, Thunderbird, ROCm, flang). The real ld.lld moves to a
# sibling directory, keeping its $ORIGIN/../lib64 runpath.
SHIM = "/usr/lib/corpus/ld-capture"
REAL_LLD = "usr/lib/llvm/23/corpus-bin/ld.lld"
LLD_DRIVER = "usr/lib/llvm/23/bin/lld"
REAL_DRIVER = "usr/lib/llvm/23/corpus-bin/lld"
WRAPPED = ("usr/lib/llvm/23/bin/ld.lld", "usr/x86_64-pc-linux-gnu/bin/ld",
           "usr/x86_64-pc-linux-gnu/bin/ld.bfd")


def wrap_linkers(base: Path) -> None:
    real = base / REAL_LLD
    llvm_lld = base / WRAPPED[0]
    if not real.exists():
        if llvm_lld.is_symlink() or not llvm_lld.is_file():
            raise SystemExit(f"{llvm_lld}: expected LLVM's ld.lld binary")
        real.parent.mkdir(exist_ok=True)
        real.parent.chmod(0o755)
        os.lchown(real.parent, USERNS_BASE, USERNS_BASE)
        os.rename(llvm_lld, real)
    # Clang can invoke the generic lld driver directly for AMDGPU links.
    # Leave unrelated driver symlinks alone. The real binary needs the same
    # relative library search path as ld.lld.
    driver = base / LLD_DRIVER
    saved = base / REAL_DRIVER
    wrapped = WRAPPED
    if not saved.exists() and not driver.is_symlink() and driver.is_file():
        os.link(driver, saved)
    if saved.is_file():
        if driver.exists() and not driver.is_symlink() and not driver.samefile(saved):
            raise SystemExit(f"{driver}: differs from the saved generic LLD driver")
        wrapped += (LLD_DRIVER,)
    for rel in wrapped:
        path = base / rel
        if rel not in (WRAPPED[0], LLD_DRIVER) and not path.is_symlink() and not path.exists():
            continue
        if path.is_symlink() and os.readlink(path) == SHIM:
            continue
        temp = path.with_name(f".{path.name}.corpus")
        if temp.is_symlink() or temp.exists():
            temp.unlink()
        temp.symlink_to(SHIM)
        os.lchown(temp, USERNS_BASE, USERNS_BASE)
        temp.replace(path)


def install_scripts(base: Path) -> None:
    wrap_linkers(base)
    dest = base / "usr/lib/corpus"
    dest.mkdir(parents=True, exist_ok=True)
    for src, name in IN_ROOT_FILES.items():
        target = dest / name
        if not target.parent.exists():
            target.parent.mkdir(parents=True)
            os.lchown(target.parent, USERNS_BASE, USERNS_BASE)
        data = (HERE / src).read_bytes()
        if not target.exists() or target.read_bytes() != data:
            # Replace by rename: a running container's bash still reads
            # the old script, which an in-place rewrite would corrupt.
            temp = target.with_name(f".{target.name}.new")
            temp.write_bytes(data)
            temp.chmod(0o755)
            os.lchown(temp, USERNS_BASE, USERNS_BASE)
            temp.replace(target)
        target.chmod(0o755)


def dir_bytes(path: Path) -> int:
    out = subprocess.run(["du", "-sxb", str(path)], capture_output=True, text=True)
    try:
        return int(out.stdout.split()[0])
    except (IndexError, ValueError):
        return -1


def reverse_dependency_counts(base: Path, cps: set[str]) -> dict[str, int]:
    """How many selected packages name each package in their dependencies.

    Building widely used packages first lets their binary packages (saved
    with FEATURES=buildpkg) serve every later job instead of each job
    rebuilding them from source in parallel.
    """
    import re
    atom = re.compile(r"[A-Za-z0-9+_.-]+/[A-Za-z0-9+_-]+(?:-[A-Za-z0-9+_-]+)*")
    counts: dict[str, int] = {}
    cache = base / "var/db/repos/gentoo/metadata/md5-cache"
    for entry in cache.glob("*/*"):
        cp_self = None
        seen = set()
        try:
            text = entry.read_text(errors="replace")
        except OSError:
            continue
        for line in text.splitlines():
            if not line.startswith(("DEPEND=", "RDEPEND=", "BDEPEND=", "IDEPEND=")):
                continue
            for word in line.split("=", 1)[1].split():
                m = atom.search(word)
                if not m:
                    continue
                name = m.group(0)
                # Strip a version suffix: cat/pkg-1.2 -> cat/pkg
                while name not in cps and "-" in name.split("/", 1)[1]:
                    name = name.rsplit("-", 1)[0]
                if name in cps:
                    seen.add(name)
        cp_self = str(entry.parent.name) + "/" + re.sub(r"-[0-9].*$", "", entry.name)
        for name in seen - {cp_self}:
            counts[name] = counts.get(name, 0) + 1
    return counts


def prune_distfiles(root: Path, results: Path, low_gb: int, high_gb: int) -> None:
    """Delete least recently used source archives when disk runs low.

    Distfiles are only needed while a package (or a dependency built from
    source) is being built; they can be fetched again from Gentoo mirrors.
    """
    if shutil.disk_usage(root).free / 2**30 >= low_gb:
        return
    files = sorted((p for p in (root / "distfiles").iterdir() if p.is_file()),
                   key=lambda p: p.stat().st_atime)
    freed = 0
    for p in files:
        if shutil.disk_usage(root).free / 2**30 >= high_gb:
            break
        freed += p.stat().st_size
        p.unlink(missing_ok=True)
    log(results, f"pruned {freed / 2**30:.1f} GiB of distfiles")


COPYLEFT = re.compile(r"(^|[^A])(GPL|LGPL|AGPL|MPL|EPL|CDDL|OSL|EUPL|CeCILL|Sleepycat|QPL)")


def keep_sources(root: Path, rec: Path, license_text: str) -> int:
    """Hardlink a copyleft package's source archives into ROOT/sources.

    The published corpus carries these packages' object code, so their
    corresponding sources are published too. A hard link survives distfile
    pruning. Returns how many archives were missing from the distfile cache.
    """
    if not COPYLEFT.search(license_text):
        return 0
    try:
        names = json.loads((rec / "installed.json").read_text()).get("target_distfiles", [])
    except (OSError, ValueError):
        return 0
    dest = root / "sources"
    dest.mkdir(exist_ok=True)
    missing = 0
    for name in names:
        src, dst = root / "distfiles" / name, dest / name
        if dst.exists():
            continue
        try:
            os.link(src, dst)
        except FileNotFoundError:
            missing += 1
        except FileExistsError:
            pass
    return missing


def mount_overlay(lowers: list[Path], upper: Path, work: Path, merged: Path) -> None:
    # The upper dir's owner is the merged root's owner.
    os.chown(upper, USERNS_BASE, USERNS_BASE)
    subprocess.run(
        ["mount", "-t", "overlay", "overlay", "-o",
         f"lowerdir={':'.join(map(str, lowers))},upperdir={upper},workdir={work}", str(merged)],
        check=True,
    )


def mounts_under(path: Path) -> list[str]:
    root = str(path.resolve())
    with open("/proc/self/mountinfo") as f:
        points = [line.split()[4].replace("\\040", " ") for line in f]
    return [m for m in points if m == root or m.startswith(root + "/")]


def is_mount(path: Path) -> bool:
    """Unlike os.path.ismount, also true for a bind mount within one filesystem."""
    return str(path.resolve()) in mounts_under(path)


def safe_rmtree(path: Path) -> None:
    """rmtree that refuses to cross a mount (a bind of the shared binpkg pool
    under PATH would be emptied)."""
    left = mounts_under(path)
    if left:
        raise RuntimeError(f"refusing to delete {path}: still mounted: {left[:3]}")
    shutil.rmtree(path, ignore_errors=True)


def binpkg_pool(args: argparse.Namespace, slug: str, keyword: str) -> str:
    """The nspawn bind for /var/cache/binpkgs.

    Stable jobs share the pool. A ~amd64 job reads it through its own
    overlay and writes only to the overlay's upper dir, so the binary
    packages it builds never reach stable jobs: many ebuilds depend on a
    library without a slot operator (KF6 on dev-qt/qtbase:6), and a
    binary built against ~amd64's newer library fails to link against the
    stable one (undefined Qt_6.12 symbols). The job's notes and locks stay
    private too."""
    pool = args.root / "binpkgs"
    if keyword != "~amd64":
        return f"--bind={pool}:/var/cache/binpkgs:idmap"
    b = args.root / "jobs-binpkgs" / slug
    if not is_mount(b / "merged"):
        release_binpkg_pool(args, slug)
        for d in ("lower", "upper", "work", "merged"):
            (b / d).mkdir(parents=True, exist_ok=True)
        for d in ("upper", "work"):
            os.chown(b / d, USERNS_BASE, USERNS_BASE)
        # Overlayfs cannot itself be idmapped here, but its lower layer can.
        subprocess.run(["mount", "--bind", "-o", f"ro,X-mount.idmap=b:0:{USERNS_BASE}:65536",
                        str(pool), str(b / "lower")], check=True)
        subprocess.run(["mount", "-t", "overlay", "overlay", "-o",
                        f"lowerdir={b / 'lower'},upperdir={b / 'upper'},workdir={b / 'work'}",
                        str(b / "merged")], check=True)
    return f"--bind={b / 'merged'}:/var/cache/binpkgs"


def release_binpkg_pool(args: argparse.Namespace, slug: str) -> None:
    b = args.root / "jobs-binpkgs" / slug
    if not b.exists():
        return
    for d in ("merged", "lower"):
        # The lower stays busy for a moment after the overlay goes.
        for _ in range(20):
            if not is_mount(b / d):
                break
            subprocess.run(["umount", str(b / d)], capture_output=True)
            time.sleep(0.25)
        else:
            subprocess.run(["umount", "-l", str(b / d)], capture_output=True)
    safe_rmtree(b)


def nspawn(args: argparse.Namespace, merged: Path, rec: Path, argv: list[str],
           pool_bind: str | None = None) -> list[str]:
    return [
        "timeout", "--kill-after=120", str(args.timeout),
        "systemd-nspawn", "-q", "--register=no", "--keep-unit",
        f"--private-users={USERNS_BASE}:65536", "--private-users-ownership=off",
        "--resolv-conf=copy-host", "--console=pipe", "-D", str(merged),
        f"--bind={args.root / 'store'}:/corpus/store:idmap",
        f"--bind={rec}:/corpus/records:idmap",
        f"--bind={args.root / 'distfiles'}:/var/cache/distfiles:idmap",
        pool_bind or f"--bind={args.root / 'binpkgs'}:/var/cache/binpkgs:idmap",
        f"--setenv=MAKEOPTS=-j{args.jobs} -l{args.load}",
        *argv,
    ]


def stage_dependencies(args: argparse.Namespace, row: dict, rec: Path, job: Path, logf,
                       extra_etc: dict[str, str] | None = None, keep_unplanned: bool = False,
                       pool_bind: str | None = None):
    """Install the job's dependencies on reused layers (dep_layers.py).

    Returns (lower dirs for the build, layer chain to release, info), or
    (None, [], info) when the job must install its dependencies the usual
    way: planning failed, the install failed, or it did not match the plan.
    """
    cpv, keyword = row["cpv"], row["keyword"]
    info: dict = {}
    base = args.root / BASE_DIR
    plan = job / "plan"
    for d in ("upper", "work", "merged"):
        (plan / d).mkdir(parents=True)
    mount_overlay([base], plan / "upper", plan / "work", plan / "merged")
    try:
        if keyword == "~amd64":
            kw = plan / "merged/etc/portage/package.accept_keywords"
            kw.mkdir(parents=True, exist_ok=True)
            (kw / "corpus-target").write_text(f"={cpv} ~amd64\n")
        # Extra Portage configuration (run-tests.py: USE=test and
        # FEATURES=test for the target), part of the plan and the job.
        for rel, text in (extra_etc or {}).items():
            path = plan / "merged/etc/portage" / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        shift_owner(plan / "upper")
        t0 = time.time()
        subprocess.run(nspawn(args, plan / "merged", rec, [
            "python3", "/usr/lib/corpus/resolve-deps.py", cpv, "/corpus/records/plan.json",
            "/corpus/records/plan.log"], pool_bind), stdout=logf, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL)
        info["plan_seconds"] = round(time.time() - t0, 1)
    finally:
        subprocess.run(["umount", str(plan / "merged")], capture_output=True)
    # The job's configuration (keywords, USE) goes in its own top layer.
    config = job / "config"
    for sub in ("package.accept_keywords", "package.use", "package.mask", "package.env", "env", "patches"):
        src = plan / "upper/etc/portage" / sub
        if src.is_dir():
            shutil.copytree(src, config / "etc/portage" / sub)
    config.mkdir(exist_ok=True)
    shift_owner(config)
    shutil.rmtree(plan)
    try:
        planned_list = json.loads((rec / "plan.json").read_text())
    except (OSError, ValueError):
        planned_list = {"status": "missing"}
    if planned_list.get("status") != 0:
        info["fallback"] = "plan failed"
        return None, [], info
    planned = {dep_layers.key_of(p["cpv"], p["use"], p["build_time"]) for p in planned_list["packages"]} - BASE_KEYS
    from_source = {p["cpv"] for p in planned_list["packages"] if p["type"] != "binary"}

    chain = STORE.acquire(planned)
    layer = STORE.new_dir()
    lowers = [config, *(STORE.fs(lid) for lid in chain), base]
    mount_overlay(lowers, layer / "fs", layer / "work", job / "merged")
    try:
        subprocess.run(nspawn(args, job / "merged", rec, ["/usr/lib/corpus/build-one.sh", cpv, keyword, "deps"],
                              pool_bind),
                       stdout=logf, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL)
        installed = dep_layers.vdb_keys(job / "merged", BASE_KEYS)
    finally:
        subprocess.run(["umount", str(job / "merged")], capture_output=True)
    deps_exit = (rec / "deps.exit").read_text().strip() if (rec / "deps.exit").exists() else None
    # Packages built from source get a new build time: compare those by
    # version and USE only.
    loose = lambda keys: {(k[0], k[1], "" if k[0] in from_source else k[2]) for k in keys}
    info["reused"] = len(STORE.layers[chain[0]]["keys"]) if chain else 0
    info["installed"] = len(installed) - info["reused"]
    if deps_exit == "0" and keep_unplanned and loose(installed) != loose(planned):
        # The test runner's two arms share whatever was installed: use it
        # for this job only, not as a cached layer, and say what differed.
        info["unplanned"] = [d[0] for d in sorted(loose(installed) ^ loose(planned))[:10]]
        private = job / "private-layer"
        shutil.rmtree(layer / "work", ignore_errors=True)
        os.rename(layer, private)
        return [config, private / "fs", *(STORE.fs(l) for l in chain), base], chain, info
    if deps_exit != "0" or loose(installed) != loose(planned):
        STORE.release(chain)
        shutil.rmtree(layer, ignore_errors=True)
        if deps_exit == "0":
            diff = sorted(loose(installed) ^ loose(planned))[:10]
            info["fallback"] = f"installed set differs from plan: {[d[0] for d in diff]}"
        else:
            info["fallback"] = f"deps exit {deps_exit}"
        # The failed install's log stays as deps-failed.log: the fallback
        # (or a test skip) otherwise has no cause on record.
        if (rec / "deps.log").exists():
            os.replace(rec / "deps.log", rec / "deps-failed.log")
        for name in ("deps.exit", "deps.end", "start", "accept_keywords", "package_use"):
            (rec / name).unlink(missing_ok=True)
        return None, [], info
    if info["installed"] < 3:
        # Too little to be worth a cached layer: used by this job only and
        # deleted with it (run_job removes job/private-layer).
        private = job / "private-layer"
        shutil.rmtree(layer / "work", ignore_errors=True)
        os.rename(layer, private)
        return [config, private / "fs", *(STORE.fs(l) for l in chain), base], chain, info
    lid = STORE.add(layer, chain, installed)
    chain = [lid, *chain]
    return [config, *(STORE.fs(l) for l in chain), base], chain, info


def run_job(args: argparse.Namespace, row: dict) -> dict:
    cp, cpv, keyword = row["cp"], row["cpv"], row["keyword"]
    slug = cp.replace("/", "__")
    out = args.results / "pkgs" / slug
    if (out / "done.json").exists():
        return json.loads((out / "done.json").read_text())
    if out.exists():
        shutil.rmtree(out)
    rec = out / "records"
    rec.mkdir(parents=True)
    rec.chmod(0o1777)
    job = args.root / "jobs" / slug
    if job.exists():
        subprocess.run(["umount", "-l", str(job / "merged")], capture_output=True)
        safe_rmtree(job)
    for d in ("upper", "work", "merged"):
        (job / d).mkdir(parents=True)
    pool_bind = binpkg_pool(args, slug, keyword)
    started = time.time()
    log(args.results, f"start {cpv} ({keyword})")
    lowers, chain, layer_info = None, [], None
    logf = open(out / "nspawn.log", "ab")
    if STORE is not None:
        try:
            lowers, chain, layer_info = stage_dependencies(args, row, rec, job, logf, pool_bind=pool_bind)
        except Exception as e:  # never lose the job to the cache
            layer_info = {"fallback": f"error: {e!r}"[:300]}
            lowers, chain = None, []
    stage = "build" if lowers else "all"
    mount_overlay(lowers or [args.root / BASE_DIR], job / "upper", job / "work", job / "merged")
    cmd = nspawn(args, job / "merged", rec, ["/usr/lib/corpus/build-one.sh", cpv, keyword, stage], pool_bind)
    peak = [0]
    done = threading.Event()

    def sample() -> None:
        # Builds clean their trees on success, so sample the peak while running.
        while not done.wait(60):
            peak[0] = max(peak[0], dir_bytes(job / "upper"))

    sampler = threading.Thread(target=sample, daemon=True)
    sampler.start()
    with logf:
        proc = subprocess.run(cmd, stdout=logf, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL)
    done.set()
    sampler.join()
    elapsed = time.time() - started
    scratch = dir_bytes(job / "upper")
    scratch = max(scratch, peak[0])
    subprocess.run(["umount", str(job / "merged")], capture_output=True)
    if is_mount(job / "merged"):
        subprocess.run(["umount", "-l", str(job / "merged")], capture_output=True)
    safe_rmtree(job)
    release_binpkg_pool(args, slug)
    if STORE is not None:
        STORE.release(chain)

    def exit_of(name: str):
        p = rec / f"{name}.exit"
        return int(p.read_text()) if p.exists() else None

    result = {
        "cp": cp, "cpv": cpv, "keyword": keyword,
        "nspawn_exit": proc.returncode, "timed_out": proc.returncode in (124, 137),
        "seconds": round(elapsed, 1), "scratch_bytes": max(scratch, peak[0]),
        "deps_exit": exit_of("deps"), "lld_exit": exit_of("build-lld"),
        "bfd_exit": exit_of("build-bfd"),
        "links_lld": len(list((rec / "links-lld").glob("*.json"))) if (rec / "links-lld").exists() else 0,
        "links_bfd": len(list((rec / "links-bfd").glob("*.json"))) if (rec / "links-bfd").exists() else 0,
    }
    if layer_info is not None:
        result["layers"] = layer_info
    for name in ("start", "deps.end", "build-lld.end", "build-bfd.end", "end"):
        p = rec / name
        if p.exists():
            result[f"t_{name.replace('.', '_').replace('-', '_')}"] = int(p.read_text())
    if (result["lld_exit"] == 0 or result["bfd_exit"] == 0) and result["links_lld"] + result["links_bfd"]:
        result["sources_missing"] = keep_sources(args.root, rec, row.get("license", ""))
    (out / "done.json").write_text(json.dumps(result, indent=1) + "\n")
    log(args.results, f"done {cpv} {elapsed:.0f}s deps={result['deps_exit']} "
        f"lld={result['lld_exit']} bfd={result['bfd_exit']} links={result['links_lld'] + result['links_bfd']} "
        f"scratch={scratch / 2**30:.1f}G")
    return result


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--root", type=Path, default=Path("/root/gentoo-corpus"))
    ap.add_argument("--results", type=Path, default=None)
    ap.add_argument("--selection", type=Path, default=None)
    ap.add_argument("--sample", type=int, help="random sample size of selected packages")
    ap.add_argument("--seed", type=int, default=20261215)
    ap.add_argument("--packages", nargs="*", help="explicit category/package names")
    ap.add_argument("--workers", type=int, default=12)
    ap.add_argument("--jobs", type=int, default=8, help="make -j per package")
    ap.add_argument("--load", type=int, default=os.cpu_count())
    ap.add_argument("--timeout", type=int, default=4 * 3600)
    ap.add_argument("--min-free-gb", type=int, default=60)
    ap.add_argument("--prune-distfiles-below-gb", type=int, default=100)
    ap.add_argument("--order", choices=["name", "revdeps"], default="revdeps")
    ap.add_argument("--layers", type=Path,
                    help="reuse dependency installs from this layer cache (see dep_layers.py)")
    ap.add_argument("--layers-budget-gb", type=int, default=120)
    args = ap.parse_args()
    args.results = args.results or args.root / "results"
    args.selection = args.selection or args.results / "selection.jsonl"
    (args.results / "pkgs").mkdir(parents=True, exist_ok=True)

    rows = [json.loads(line) for line in args.selection.read_text().splitlines()]
    selected = {r["cp"]: r for r in rows if r["status"] == "selected"}
    if args.packages:
        todo = [selected[p] for p in args.packages]
    else:
        todo = sorted(selected.values(), key=lambda r: r["cp"])
        if args.sample:
            todo = random.Random(args.seed).sample(todo, args.sample)
        if args.order == "revdeps":
            counts = reverse_dependency_counts(args.root / "base", set(selected))
            todo.sort(key=lambda r: (-counts.get(r["cp"], 0), r["cp"]))
    install_scripts(args.root / BASE_DIR)
    if args.layers:
        global STORE, BASE_KEYS
        STORE = dep_layers.Store(args.layers, args.layers_budget_gb << 30)
        BASE_KEYS = dep_layers.vdb_keys(args.root / BASE_DIR, set())
    log(args.results, f"run: {len(todo)} packages, {args.workers} workers, -j{args.jobs}")

    stop = threading.Event()

    def guarded(row: dict):
        with PRUNE_LOCK:
            prune_distfiles(args.root, args.results, args.prune_distfiles_below_gb,
                            args.prune_distfiles_below_gb + 40)
        while not stop.is_set():
            free = shutil.disk_usage(args.root).free / 2**30
            if free >= args.min_free_gb:
                break
            log(args.results, f"waiting: {free:.0f} GiB free")
            time.sleep(60)
        if stop.is_set():
            return None
        return run_job(args, row)

    with ThreadPoolExecutor(args.workers) as pool:
        futures = {pool.submit(guarded, r): r for r in todo}
        try:
            for fut in as_completed(futures):
                try:
                    fut.result()
                except Exception as e:  # noqa: BLE001 - keep the run going
                    log(args.results, f"error {futures[fut]['cpv']}: {e}")
        except KeyboardInterrupt:
            stop.set()
            raise
    log(args.results, "run finished")
    return 0


if __name__ == "__main__":
    sys.exit(main())
