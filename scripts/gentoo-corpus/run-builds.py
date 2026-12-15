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

HERE = Path(__file__).resolve().parent
IN_ROOT_FILES = {
    "ld-capture.py": "ld-capture",
    "build-one.sh": "build-one.sh",
    "collect.py": "collect.py",
    "select-packages.py": "select-packages.py",
    "install-deps.py": "install-deps.py",
}
LOCK = threading.Lock()
PRUNE_LOCK = threading.Lock()


def log(results: Path, msg: str) -> None:
    line = f"{time.strftime('%Y-%m-%dT%H:%M:%S')} {msg}"
    with LOCK:
        print(line, flush=True)
        with open(results / "progress.log", "a") as f:
            f.write(line + "\n")


def install_scripts(base: Path) -> None:
    dest = base / "usr/lib/corpus"
    dest.mkdir(parents=True, exist_ok=True)
    for src, name in IN_ROOT_FILES.items():
        target = dest / name
        data = (HERE / src).read_bytes()
        if not target.exists() or target.read_bytes() != data:
            # Replace by rename: a running container's bash still reads
            # the old script, which an in-place rewrite would corrupt.
            temp = target.with_name(f".{name}.new")
            temp.write_bytes(data)
            temp.chmod(0o755)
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
        shutil.rmtree(job)
    for d in ("upper", "work", "merged"):
        (job / d).mkdir(parents=True)
    subprocess.run(
        ["mount", "-t", "overlay", "overlay", "-o",
         f"lowerdir={args.root / 'base'},upperdir={job / 'upper'},workdir={job / 'work'}",
         str(job / "merged")],
        check=True,
    )
    started = time.time()
    log(args.results, f"start {cpv} ({keyword})")
    cmd = [
        "timeout", "--kill-after=120", str(args.timeout),
        "systemd-nspawn", "-q", "--register=no", "--keep-unit",
        "--resolv-conf=copy-host", "--console=pipe", "-D", str(job / "merged"),
        f"--bind={args.root / 'store'}:/corpus/store",
        f"--bind={rec}:/corpus/records",
        f"--bind={args.root / 'distfiles'}:/var/cache/distfiles",
        f"--bind={args.root / 'binpkgs'}:/var/cache/binpkgs",
        f"--setenv=MAKEOPTS=-j{args.jobs} -l{args.load}",
        "/usr/lib/corpus/build-one.sh", cpv, keyword,
    ]
    peak = [0]
    done = threading.Event()

    def sample() -> None:
        # Builds clean their trees on success, so sample the peak while running.
        while not done.wait(60):
            peak[0] = max(peak[0], dir_bytes(job / "upper"))

    sampler = threading.Thread(target=sample, daemon=True)
    sampler.start()
    with open(out / "nspawn.log", "wb") as logf:
        proc = subprocess.run(cmd, stdout=logf, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL)
    done.set()
    sampler.join()
    elapsed = time.time() - started
    scratch = dir_bytes(job / "upper")
    scratch = max(scratch, peak[0])
    subprocess.run(["umount", str(job / "merged")], capture_output=True)
    shutil.rmtree(job, ignore_errors=True)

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
    install_scripts(args.root / "base")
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
