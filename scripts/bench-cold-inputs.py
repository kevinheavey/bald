#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Time links with verified input page-cache residency.

    scripts/bench-cold-inputs.py --inputs BENCH_ROOT \\
        --linker bald=target/release/bald --linker mold=/path/to/mold \\
        [--workload clang-debug ...] [--rounds 6] [--json report.json] \\
        [--fail-above 1.05]

To sweep one Bald binary against its automatic worker policy, supply
one --linker and one or more --workers N options. Use --paired-inputs to
verify evicted and warm runs together. Both use fresh outputs and
disable Bald's cache. Worker diagnostics also work on non-ext4 storage,
but the regression gate still requires ext4.

The other harnesses keep inputs warm (which once hid a 5.5x MADV_RANDOM
regression). By default each timed link first evicts the workload's inputs with
POSIX_FADV_DONTNEED and checks with mincore that they left the cache; linker
binaries and system libraries stay warm.

BENCH_ROOT is the Mold README corpus: each workload directory holds an `rsp`
response file whose paths are relative to it. An arm whose binary is named
`bald` runs under the driver name the capture was written for (`ld.lld` for
Chrome), as `bench-large-cpp.py` runs it. The first --linker is the
reference A; every other arm is reported as B/A, the paired geometric-mean
ratio with a Student-t 95% interval on log ratios, per workload and as an
equal-workload geometric mean. --fail-above R exits 1 when any arm is
clearly slower than the reference on some workload (interval lower bound
above R), so a candidate can be gated against a control.
"""

from __future__ import annotations

import argparse
import ctypes
import hashlib
import json
import mmap
import os
import shlex
import subprocess
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import bench_env  # noqa: E402
import bench_exec  # noqa: E402
import bench_stats  # noqa: E402
from bench_manifest import linux_host_controls, sha256  # noqa: E402
from large_cpp_corpus import captured_flavor  # noqa: E402
from large_cpp_validate import output_digest  # noqa: E402

DEFAULT_WORKLOADS = ("clang-debug", "firefox-release", "chrome-release-x86_64")
# Eviction can fail silently, for instance while another process maps the
# files. A cold timing with most of its input still cached is a warm timing.
MAX_RESIDENT_FRACTION = 0.05

_libc = None
if sys.platform.startswith("linux"):
    _libc = ctypes.CDLL("libc.so.6", use_errno=True)
    _libc.mmap.restype = ctypes.c_void_p
    _libc.mmap.argtypes = [ctypes.c_void_p, ctypes.c_size_t, ctypes.c_int,
                           ctypes.c_int, ctypes.c_int, ctypes.c_long]
    _libc.munmap.argtypes = [ctypes.c_void_p, ctypes.c_size_t]
    _libc.mincore.argtypes = [ctypes.c_void_p, ctypes.c_size_t, ctypes.c_char_p]
PAGE = os.sysconf("SC_PAGE_SIZE")


def input_files(workload: Path) -> list[Path]:
    """Every regular file under the workload directory."""
    files = []
    for directory, _, names in os.walk(workload):
        for name in names:
            path = Path(directory) / name
            if path.is_file() and not path.is_symlink():
                files.append(path)
    return files


def evict(files: list[Path]) -> None:
    for path in files:
        fd = os.open(path, os.O_RDONLY)
        try:
            os.posix_fadvise(fd, 0, 0, os.POSIX_FADV_DONTNEED)
        finally:
            os.close(fd)


def resident(files: list[Path]) -> tuple[int, int]:
    """(resident bytes, total bytes) of the files, by mincore."""
    cached = total = 0
    for path in files:
        fd = os.open(path, os.O_RDONLY)
        try:
            size = os.fstat(fd).st_size
            if size == 0:
                continue
            total += size
            address = _libc.mmap(None, size, mmap.PROT_READ, mmap.MAP_SHARED, fd, 0)
            if address in (None, ctypes.c_void_p(-1).value):
                raise OSError(ctypes.get_errno(), "cannot map input", path)
            try:
                pages = (size + PAGE - 1) // PAGE
                vector = ctypes.create_string_buffer(pages)
                if _libc.mincore(ctypes.c_void_p(address), size, vector):
                    raise OSError(ctypes.get_errno(), "cannot measure residency", path)
                cached += sum(byte & 1 for byte in vector.raw) * PAGE
                if size % PAGE and vector.raw[-1] & 1:
                    cached -= PAGE - size % PAGE
            finally:
                if _libc.munmap(ctypes.c_void_p(address), size):
                    raise OSError(ctypes.get_errno(), "cannot unmap input", path)
        finally:
            os.close(fd)
    return min(cached, total), total


def filesystem(path: Path) -> str:
    return subprocess.check_output(
        ["findmnt", "-n", "-o", "FSTYPE", "-T", str(path)], text=True
    ).strip()


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--inputs", type=Path, required=True)
    parser.add_argument("--linker", action="append", required=True, metavar="NAME=PATH")
    parser.add_argument("--workload", action="append", default=[])
    parser.add_argument("--workers", type=int, action="append", default=[],
                        help="compare this width with automatic selection on one linker")
    residency = parser.add_mutually_exclusive_group()
    residency.add_argument("--warm-inputs", action="store_true",
                           help="read and verify resident inputs before every worker sample")
    residency.add_argument("--paired-inputs", action="store_true",
                           help="run both worker sweeps and require matching inputs, binary and outputs")
    parser.add_argument("--rounds", type=int, default=6)
    parser.add_argument("--output-root", type=Path, default=Path("/tmp"))
    parser.add_argument("--json", type=Path)
    parser.add_argument("--fail-above", type=float)
    args = parser.parse_args()
    if args.rounds < 1:
        parser.error("--rounds must be positive")
    if (args.warm_inputs or args.paired_inputs) and not args.workers:
        parser.error("--warm-inputs and --paired-inputs require a worker sweep")
    if args.workers:
        if len(args.linker) != 1 or args.rounds < 2:
            parser.error("worker sweeps require one linker and at least two rounds")
        if any(not 1 <= n <= 4096 for n in args.workers) or len(set(args.workers)) != len(args.workers):
            parser.error("worker widths must be distinct integers from 1 to 4096")
    elif len(args.linker) < 2:
        parser.error("give at least two --linker arms")
    arms = {}
    for value in args.linker:
        name, _, path = value.partition("=")
        if not name or not path or name in arms:
            parser.error(f"bad or repeated --linker {value!r}")
        arms[name] = str(Path(path).resolve())
    args.widths = {}
    if args.workers:
        args.widths = {"auto": 0, **{f"workers-{n}": n for n in args.workers}}
        arms = dict.fromkeys(args.widths, next(iter(arms.values())))
    args.arms = arms
    args.workload = args.workload or list(DEFAULT_WORKLOADS)
    return args


def worker_inputs(args):
    """Identify the binary and the files in each capture outside the timed links."""
    workloads = {}
    for name in args.workload:
        root = (args.inputs / name).resolve()
        files = sorted(input_files(root))
        digest = hashlib.sha256()
        for path in files:
            digest.update(os.fsencode(path.relative_to(root)) + b"\0")
            digest.update(bytes.fromhex(sha256(path)))
        workloads[name] = {"sha256": digest.hexdigest(), "files": len(files),
                           "bytes": sum(path.stat().st_size for path in files),
                           "filesystem": filesystem(root)}
    return {"linker_sha256": sha256(args.arms["auto"]), "inputs": workloads}


def check_pair(evicted, warm):
    def controls(report):
        chain = report["host"]["cgroup_chain_leaf_to_root"]
        return report["affinity"], [(item["path"], item["cpu_max"]) for item in chain]

    if controls(evicted) != controls(warm):
        raise RuntimeError("affinity or CPU quota changed between worker sweeps")
    for name, entry in evicted["workloads"].items():
        if entry["output_digest"] != warm["workloads"][name]["output_digest"]:
            raise RuntimeError(f"{name}: warm output differs from evicted output")


def main() -> int:
    args = parse_args()
    if not sys.platform.startswith("linux"):
        print("cold-inputs: Linux page-cache controls are required", file=sys.stderr)
        return 2
    output_root = args.output_root.resolve()
    output_root.mkdir(parents=True, exist_ok=True)
    fs = filesystem(output_root)
    if fs != "ext4" and (not args.workers or args.fail_above is not None):
        print(f"cold-inputs: output root is {fs}, not ext4", file=sys.stderr)
        return 2
    for workload in args.workload:
        cwd = (args.inputs / workload).resolve()
        if not (cwd / "rsp").is_file():
            print(f"cold-inputs: missing {cwd / 'rsp'}", file=sys.stderr)
            return 2
    if args.paired_inputs:
        identity = worker_inputs(args)
        print("Evicted inputs", flush=True)
        evicted, failed = sweep(args, output_root, fs, False)
        print("Warm inputs", flush=True)
        warm, warm_failed = sweep(args, output_root, fs, True)
        if worker_inputs(args) != identity:
            raise RuntimeError("linker or input files changed during worker sweeps")
        check_pair(evicted, warm)
        report = {"schema": "bald.worker-pair.v1", **identity, "evicted": evicted, "warm": warm}
        failed |= warm_failed
    else:
        report, failed = sweep(args, output_root, fs, args.warm_inputs)
    if args.json:
        args.json.write_text(json.dumps(report, indent=2) + "\n")
    return 1 if failed else 0


def sweep(args, output_root, fs, warm_inputs):
    environment = bench_env.controlled_environment()
    environment["BALD_CACHE"] = "0"
    names = list(args.arms)
    report = {
        "schema": "bald.cold-inputs.v2",
        "timing_boundary": "bench_exec ready/go before exec; parent-visible completion",
        "sample_isolation": "drain descendants before the next eviction",
        "arms": {name: path for name, path in args.arms.items()},
        "rounds": args.rounds,
        "filesystem": fs,
        "estimand": bench_stats.ESTIMAND,
        "workloads": {},
    }
    if args.workers:
        report.update(schema="bald.worker-sweep.v1", workers=args.widths,
                      warm_inputs=warm_inputs, host=linux_host_controls(),
                      affinity=sorted(os.sched_getaffinity(0)))
    failed = False
    rows = {name: [] for name in names[1:]}
    for workload in args.workload:
        cwd = (args.inputs / workload).resolve()
        if args.workers:
            flags = shlex.split((cwd / "rsp").read_text(), comments=False)
            overrides = ("threads", "no-threads", "thread-count")
            if any(
                flag == "--" or flag.startswith("@")
                or (flag.startswith("-") and flag.lstrip("-").startswith(overrides))
                for flag in flags
            ):
                raise ValueError(f"{workload}: use a flat capture without worker overrides or --")
        files = input_files(cwd)
        output = output_root / f"cold-{workload}.out"
        # argv[0] selects Bald's archive and DT_NEEDED policy.
        flavor, _ = captured_flavor(cwd / "rsp")
        commands = dict(args.arms)
        for name, path in args.arms.items():
            if args.workers or (flavor != "ld" and Path(path).name == "bald"):
                link_dir = output_root / f"cold-as-{name}"
                link_dir.mkdir(exist_ok=True)
                driver = link_dir / flavor
                if not driver.is_symlink() or driver.resolve() != Path(path):
                    driver.unlink(missing_ok=True)
                    driver.symlink_to(path)
                commands[name] = str(driver)
        times = {name: [] for name in names}
        residency = []
        eviction_retries = 0
        digest = None

        def link(name: str) -> float:
            nonlocal digest, eviction_retries
            output.unlink(missing_ok=True)
            if warm_inputs:
                for path in files:
                    with path.open("rb") as source:
                        while source.read(1 << 20):
                            pass
            else:
                evict(files)
            cached, total = resident(files)
            # DONTNEED is advisory. Retry transiently pinned pages only
            # before timing. Never retry a measured link or relax the limit.
            if not warm_inputs and args.workers:
                for delay in (0.025, 0.1, 0.25):
                    if not total or cached / total <= MAX_RESIDENT_FRACTION:
                        break
                    eviction_retries += 1
                    time.sleep(delay)
                    evict(files)
                    cached, total = resident(files)
            if not total:
                raise RuntimeError(f"{workload}: no measurable input bytes")
            residency.append(cached / total)
            wrong = total - cached if warm_inputs else cached
            if wrong / total > MAX_RESIDENT_FRACTION:
                raise RuntimeError(f"{workload}: unexpected input residency {cached / total:.1%}")
            width = args.widths.get(name)
            options = [f"--threads={width}"] if width else []
            elapsed_ms, code, drained, diagnostic = bench_exec.run(
                [commands[name], "@rsp", *options, "-o", str(output)],
                cwd=cwd, environment=environment, timeout=300,
            )
            if code or not drained or not output.is_file() or output.stat().st_size == 0:
                raise RuntimeError(f"{workload} {name} failed or did not drain:\n{diagnostic}")
            if args.workers:
                current = output_digest(output)
                if digest is not None and current != digest:
                    raise RuntimeError(f"{workload}: {name} output differs from automatic selection")
                digest = current
            return elapsed_ms / 1000

        for name in names:
            link(name)  # untimed: first touches of each binary and output path
        for order in bench_stats.balanced_arm_orders(names, args.rounds, workload):
            for name in order:
                times[name].append(link(name))
        output.unlink(missing_ok=True)
        entry = {"seconds": times, "max_resident_fraction": max(residency), "ratios": {}}
        if args.workers:
            entry.update(min_resident_fraction=min(residency), output_digest=digest,
                         eviction_retries=eviction_retries)
        line = [f"{workload:24}"] + [
            f"{name} {sorted(times[name])[len(times[name]) // 2]:.3f}s" for name in names
        ]
        for name in names[1:]:
            point, low, high = bench_stats.paired_ratio(
                times[names[0]], times[name], f"cold:{workload}:{name}"
            )
            entry["ratios"][name] = {"b_over_a": point, "ci95": [low, high]}
            rows[name].append((times[names[0]], times[name]))
            line.append(f"{name}/{names[0]} {point:.3f} [{low:.3f}, {high:.3f}]")
            if args.fail_above is not None and low > args.fail_above:
                failed = True
                line.append("SLOWER")
        report["workloads"][workload] = entry
        print("  ".join(line), flush=True)
    report["aggregate"] = {}
    for name, pairs in rows.items():
        point, low, high = bench_stats.aggregate_paired_ratio(pairs, f"cold:aggregate:{name}")
        report["aggregate"][name] = {"b_over_a": point, "ci95": [low, high]}
        print(f"{'geomean':24}  {name}/{names[0]} {point:.3f} [{low:.3f}, {high:.3f}]")
    return report, failed


if __name__ == "__main__":
    sys.exit(main())
