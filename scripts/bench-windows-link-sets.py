#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Replay many captured Windows links at once, as a parallel build links.

Single-link benchmarks give each link the whole machine. Builds instead run
links beside one another: a CPython or Cargo build links dozens or hundreds of
images while other links run. This replays

* a link set (prepare-windows-quick-apps.py --all-links): every link of one
  build, in build start order, with at most J links running at once; and
* a pile: N copies of one captured link (a bench-windows-apps.py capture),
  started together, as a build's many test or tool links are.

Each trial runs one linker over the whole workload inside one job object and
reports the makespan (first start to last link exit), the job's total CPU
time and its peak commit. Arms rotate per round so that each arm runs in every
position equally often. Links must exit 0 and write their image and PDB; the
images are not run.
"""
from __future__ import annotations

import argparse
import concurrent.futures
import ctypes
import ctypes.wintypes as wt
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import platform
import random
import shutil
import statistics
import subprocess
import threading
import time

import windows_app_common as common
from script_support import save_json


class BasicAccounting(ctypes.Structure):
    _fields_ = [('TotalUserTime', ctypes.c_int64), ('TotalKernelTime', ctypes.c_int64),
                ('ThisPeriodTotalUserTime', ctypes.c_int64), ('ThisPeriodTotalKernelTime', ctypes.c_int64),
                ('TotalPageFaultCount', wt.DWORD), ('TotalProcesses', wt.DWORD), ('ActiveProcesses', wt.DWORD),
                ('TotalTerminatedProcesses', wt.DWORD)]


class BasicLimit(ctypes.Structure):
    _fields_ = [('PerProcessUserTimeLimit', ctypes.c_int64), ('PerJobUserTimeLimit', ctypes.c_int64),
                ('LimitFlags', wt.DWORD), ('MinimumWorkingSetSize', ctypes.c_size_t),
                ('MaximumWorkingSetSize', ctypes.c_size_t), ('ActiveProcessLimit', wt.DWORD),
                ('Affinity', ctypes.c_size_t), ('PriorityClass', wt.DWORD), ('SchedulingClass', wt.DWORD)]


class ExtendedLimit(ctypes.Structure):
    _fields_ = [('BasicLimitInformation', BasicLimit), ('IoInfo', ctypes.c_uint64 * 6),
                ('ProcessMemoryLimit', ctypes.c_size_t), ('JobMemoryLimit', ctypes.c_size_t),
                ('PeakProcessMemoryUsed', ctypes.c_size_t), ('PeakJobMemoryUsed', ctypes.c_size_t)]


class Job:
    """One trial's processes, for their CPU time and peak commit together."""

    def __init__(self):
        self.kernel32 = ctypes.WinDLL('kernel32', use_last_error=True)
        self.kernel32.CreateJobObjectW.restype = wt.HANDLE
        self.kernel32.AssignProcessToJobObject.argtypes = [wt.HANDLE, wt.HANDLE]
        self.kernel32.QueryInformationJobObject.argtypes = [wt.HANDLE, ctypes.c_int, ctypes.c_void_p, wt.DWORD,
                                                            ctypes.c_void_p]
        self.kernel32.CloseHandle.argtypes = [wt.HANDLE]
        self.kernel32.OpenProcess.restype = wt.HANDLE
        self.kernel32.OpenProcess.argtypes = [wt.DWORD, wt.BOOL, wt.DWORD]
        self.kernel32.QueryFullProcessImageNameW.argtypes = [wt.HANDLE, wt.DWORD, wt.LPWSTR, ctypes.POINTER(wt.DWORD)]
        self.handle = self.kernel32.CreateJobObjectW(None, None)
        if not self.handle:
            raise OSError(ctypes.get_last_error(), 'CreateJobObjectW failed')

    def add(self, process: subprocess.Popen) -> None:
        # A Bald link starts its helper process after parsing its arguments,
        # well after this; the helper inherits the job.
        if not self.kernel32.AssignProcessToJobObject(self.handle, wt.HANDLE(int(process._handle))):
            raise OSError(ctypes.get_last_error(), 'AssignProcessToJobObject failed')

    def query(self, cls: int, structure):
        value = structure()
        if not self.kernel32.QueryInformationJobObject(self.handle, cls, ctypes.byref(value),
                                                       ctypes.sizeof(value), None):
            raise OSError(ctypes.get_last_error(), 'QueryInformationJobObject failed')
        return value

    def remaining(self) -> list[str]:
        """Image names of the job's live processes."""
        class ProcessIds(ctypes.Structure):
            _fields_ = [('assigned', wt.DWORD), ('listed', wt.DWORD), ('ids', ctypes.c_size_t * 1024)]
        ids = self.query(3, ProcessIds)
        names = []
        for pid in ids.ids[:ids.listed]:
            process = self.kernel32.OpenProcess(0x1000, False, pid)  # PROCESS_QUERY_LIMITED_INFORMATION
            if not process:
                continue
            buffer, size = ctypes.create_unicode_buffer(1024), wt.DWORD(1024)
            if self.kernel32.QueryFullProcessImageNameW(process, 0, buffer, ctypes.byref(size)):
                names.append(Path(buffer.value).name.lower())
            self.kernel32.CloseHandle(process)
        return names

    def settle(self) -> dict:
        """Wait for every process (a lingering helper too), then read the totals.
        MSVC link.exe's PDB server (mspdbsrv.exe) outlives its links by design."""
        for _ in range(1200):
            if self.query(1, BasicAccounting).ActiveProcesses == 0:
                break
            if all(name == 'mspdbsrv.exe' for name in self.remaining()):
                break
            time.sleep(0.05)
        else:
            raise RuntimeError('Linker processes outlived the trial by a minute')
        accounting = self.query(1, BasicAccounting)
        limits = self.query(9, ExtendedLimit)
        self.kernel32.CloseHandle(self.handle)
        return {'cpu_seconds': (accounting.TotalUserTime + accounting.TotalKernelTime) / 1e7,
                'processes': accounting.TotalProcesses, 'peak_commit_bytes': limits.PeakJobMemoryUsed}


def parse_arm(value: str) -> tuple[str, Path]:
    name, separator, path = value.partition('=')
    if not separator or not name or not path:
        raise argparse.ArgumentTypeError('expected NAME=PATH')
    return name, Path(path).resolve()


def parse_pile(value: str) -> tuple[Path, int]:
    directory, separator, count = value.rpartition(':')
    if not separator or not count.isdigit() or int(count) < 1:
        raise argparse.ArgumentTypeError('expected CAPTURE_DIRECTORY:COPIES')
    return Path(directory).resolve(), int(count)


def load_set(directory: Path) -> tuple[str, list[dict]]:
    manifest = json.loads((directory / 'set.json').read_text())
    common.verify_inputs(manifest)
    links = [json.loads((directory / link / 'capture.json').read_text()) for link in manifest['links']]
    return manifest['name'], links


def load_capture(directory: Path) -> dict:
    manifest = json.loads((directory / 'capture.json').read_text())
    common.verify_inputs(manifest)
    return manifest


def replay_kind(arm: str) -> str:
    # replay_arguments adds RAD's documented controls (rad, rad-large-pages).
    return arm if arm.startswith('rad') else 'bald'


def trial(links: list[dict], jobs: int, arm: str, binary: Path, directory: Path) -> dict:
    """Run every link with at most `jobs` at once; links start in list order."""
    env = dict(os.environ)
    env['LIB'] = ''  # Every search path is explicit in the captured response.
    env['BALD_CACHE'] = '0'  # Time full links, not reuse of earlier trials.
    env['BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL'] = '0'
    commands = []
    for index, manifest in enumerate(links):
        link_directory = directory / f'{index:04d}'
        link_directory.mkdir(parents=True)
        output = link_directory / manifest.get('output_name', 'app.exe')
        rsp = link_directory / 'link.rsp'
        common.response(rsp, common.replay_arguments(manifest['arguments'], output, replay_kind(arm)))
        commands.append((manifest, link_directory, output, [str(binary), '@' + str(rsp)]))
    job = Job()
    lock = threading.Lock()
    start = time.perf_counter()

    def run(item):
        manifest, link_directory, output, command = item
        with (link_directory / 'link.log').open('wb') as log:
            began = time.perf_counter()
            with lock:  # Keep assignment ordered against later launches.
                process = subprocess.Popen(command, cwd=manifest['cwd'], stdout=log, stderr=subprocess.STDOUT,
                                           env=env)
                job.add(process)
            code = process.wait(timeout=1800)
            ended = time.perf_counter()
        if code or not output.is_file() or not Path(str(output) + '.pdb').is_file():
            raise RuntimeError(f'{arm}: link failed ({code}); see {link_directory / "link.log"}')
        return {'started': began - start, 'seconds': ended - began}

    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        per_link = list(pool.map(run, commands))
    makespan = time.perf_counter() - start
    totals = job.settle()
    shutil.rmtree(directory)
    return {'makespan_seconds': makespan, **totals, 'links': per_link,
            'median_link_seconds': statistics.median(link['seconds'] for link in per_link)}


def interval(ratios: list[float]) -> list[float]:
    rng = random.Random(1785646800)
    draws = sorted(statistics.median(rng.choices(ratios, k=len(ratios))) for _ in range(10000))
    return [draws[249], draws[9749]]


def summarize(trials: dict[str, list[dict]], baseline: str) -> dict:
    result = {}
    for arm, rows in trials.items():
        result[arm] = {key: statistics.median(row[key] for row in rows)
                       for key in ('makespan_seconds', 'cpu_seconds', 'median_link_seconds')}
        result[arm]['peak_commit_gib'] = statistics.median(row['peak_commit_bytes'] for row in rows) / 2**30
        if arm != baseline:
            for key in ('makespan_seconds', 'cpu_seconds'):
                ratios = [row[key] / base[key] for row, base in zip(rows, trials[baseline])]
                result[arm][f'{key}_over_{baseline}'] = statistics.median(ratios)
                result[arm][f'{key}_over_{baseline}_95_percent'] = interval(ratios)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--set', type=Path, action='append', default=[], help='Link set directory (set.json)')
    parser.add_argument('--jobs', default='1,8,48', help='Comma-separated concurrent link limits for sets')
    parser.add_argument('--pile', type=parse_pile, action='append', default=[],
                        help='CAPTURE_DIRECTORY:COPIES, started together')
    parser.add_argument('--arm', type=parse_arm, action='append', default=[],
                        help='NAME=PATH; the first arm is the baseline of the ratios (default: bald, lld)')
    parser.add_argument('--bald', type=Path, default=Path(__file__).resolve().parents[1] / 'target/release/bald.exe')
    parser.add_argument('--llvm', type=Path, default=Path(r'C:\bald-tools\llvm-22.1.8'))
    parser.add_argument('--rounds', type=int, default=6)
    parser.add_argument('--work', type=Path, default=Path(r'D:\bald-bench\link-sets'))
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    if os.name != 'nt':
        parser.error('Run on native Windows after loading windows-env.ps1')
    if not args.set and not args.pile:
        parser.error('Give at least one --set or --pile')
    arms = dict(args.arm) or {'bald': args.bald.resolve(), 'lld': args.llvm / 'bin/lld-link.exe'}
    names = list(arms)
    workloads = []
    for directory in args.set:
        name, links = load_set(directory)
        for jobs in sorted({int(value) for value in args.jobs.split(',')}):
            workloads.append({'name': f'{name}-set-j{jobs}', 'links': links, 'jobs': jobs})
    for directory, copies in args.pile:
        manifest = load_capture(directory)
        workloads.append({'name': f"{manifest['name']}-pile-{copies}", 'links': [manifest] * copies, 'jobs': copies})
    report = {'schema': 1, 'started': datetime.now(timezone.utc).isoformat(), 'host': platform.node(),
              'processors': os.cpu_count(), 'arms': {arm: common.record(path) for arm, path in arms.items()},
              'rounds': args.rounds, 'workloads': {}}
    if args.work.exists():
        shutil.rmtree(args.work)
    for workload in workloads:
        name, links, jobs = workload['name'], workload['links'], workload['jobs']
        trials = {arm: [] for arm in names}
        # An untimed warmup per arm, then each round in a rotated arm order.
        for round_index in range(-1, args.rounds):
            order = names[round_index % len(names):] + names[:round_index % len(names)]
            for arm in order:
                result = trial(links, jobs, arm, arms[arm], args.work / name / arm / f'r{round_index + 1}')
                if round_index >= 0:
                    trials[arm].append(result)
        summary = summarize(trials, names[0])
        report['workloads'][name] = {'links': len(links), 'jobs': jobs, 'summary': summary, 'trials': trials}
        save_json(args.output, report)
        line = [f'{name} ({len(links)} links, {jobs} at once):']
        for arm in names:
            row = summary[arm]
            text = f"{arm} {row['makespan_seconds']:.3f}s cpu {row['cpu_seconds']:.1f}s"
            if arm != names[0]:
                low, high = row[f'makespan_seconds_over_{names[0]}_95_percent']
                text += f" ({row[f'makespan_seconds_over_{names[0]}']:.3f} [{low:.3f}, {high:.3f}])"
            line.append(text)
        print('  '.join(line), flush=True)


if __name__ == '__main__':
    main()
