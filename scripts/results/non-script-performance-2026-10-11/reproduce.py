#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Matched-release Mach-O cold-link and alias-edit performance checks.

Usage: reproduce.py BASELINE PREVIOUS CANDIDATE [--prepare|--instructions|--timings]
BASELINE is the release before the alias fix, PREVIOUS is its initial fix.
Runs on Linux using cross-compiled arm64 objects; it checks structural output,
not native Mach-O execution. Staged binary paths have equal lengths.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import math
import os
from pathlib import Path
import re
import shutil
import statistics
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / 'scripts'))
import bench_env
import bench_exec
import bench_stats

parser = argparse.ArgumentParser()
parser.add_argument('baseline', type=Path)
parser.add_argument('previous', type=Path)
parser.add_argument('candidate', type=Path)
parser.add_argument('--prepare', action='store_true')
parser.add_argument('--relinks-only', action='store_true', help='Resume relink scenarios after completed cold-link measurements')
parser.add_argument('--instructions', action='store_true')
parser.add_argument('--timings', action='store_true')
parser.add_argument('--rounds', type=int, default=240)
parser.add_argument('--instruction-repeats', type=int, default=3)
args = parser.parse_args()
WORK = Path('/tmp/bald-alias-performance')
REC = Path(__file__).resolve().parent
WORK.mkdir(exist_ok=True)
BIN = {arm: WORK / arm / 'bald' for arm in ('base', 'prev', 'cand')}
for arm, source in zip(BIN, (args.baseline, args.previous, args.candidate)):
    BIN[arm].parent.mkdir(exist_ok=True)
    if source.resolve() != BIN[arm].resolve():
        shutil.copy2(source, BIN[arm])
sha = lambda path: hashlib.sha256(Path(path).read_bytes()).hexdigest()
env = bench_env.controlled_environment()
env.update(BALD_CACHE='0', RAYON_NUM_THREADS='1')
CORPUS = WORK / 'corpus'
CORPUS.mkdir(exist_ok=True)

def compile_one(index):
    source = CORPUS / f's{index}.c'
    obj = source.with_suffix('.o')
    if obj.exists(): return obj
    source.write_text(f'int val{index} = {index};\nint step{index}(int x) {{ return x + val{index}; }}\nint extra{index}(int x) {{ return x * 3 + {index}; }}\n')
    subprocess.run(['clang', '-target', 'arm64-apple-macos11', '-c', '-O1', str(source), '-o', str(obj)], check=True)
    return obj

with ThreadPoolExecutor(max_workers=8) as pool:
    objects = list(pool.map(compile_one, range(500)))
source = CORPUS / 'edit.c'
versions = []
for i, body in enumerate(('return x + 1;', 'volatile int y = x; y += 1; y *= 3; return y;')):
    obj = CORPUS / f'edit-{i}.o'
    source.write_text(f'int value(int x) {{ {body} }}\n')
    subprocess.run(['clang', '-target', 'arm64-apple-macos11', '-c', '-O1', str(source), '-o', str(obj)], check=True)
    versions.append(obj.read_bytes())
edit = CORPUS / 'edit.o'
edit.write_bytes(versions[0])
common = ['--no-fork', '-arch', 'arm64', '-platform_version', 'macos', '14.0', '14.0', '-dylib', '-install_name', '/usr/lib/perf.dylib']
inputs = [str(p) for p in objects]
rsp = CORPUS / 'inputs.rsp'
rsp.write_text('\n'.join(inputs) + '\n')
aliases = [arg for i in range(1000) for arg in ('-alias', f'_step{i % 500}', f'_alias{i}')]
cases = {
    'macho-one': common + [str(objects[0])],
    'macho-one-alias': common + [str(objects[0]), '-alias', '_step0', '_alias'],
    'macho-500': common + [f'@{rsp}'],
    'macho-500-one-alias': common + [f'@{rsp}', '-alias', '_step0', '_alias'],
    'macho-500-1000-aliases': common + [f'@{rsp}', *aliases],
}
report_path = REC / 'measurements.json'
report = json.loads(report_path.read_text()) if report_path.exists() else {'cold': {}, 'relink': {}}
if any(report.get('builds', {}).get(arm, {}).get('sha256') != sha(path) for arm, path in BIN.items()):
    report = {'cold': {}, 'relink': {}}
report.update({
    'scope': 'Synthetic affected-path comparisons, not a native macOS runtime benchmark',
    'revisions': {'base': '74e8d753', 'prev': 'b1d1769e', 'cand': subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()},
    'builds': {arm: {'path': str(path), 'sha256': sha(path)} for arm, path in BIN.items()},
    'regime': 'warm inputs, one Rayon worker, --no-fork, fresh cold outputs; primed caches for alias edits',
    'instruction_budget_percent': 1.5,
    'instruction_scheduler': 'Valgrind fair scheduling, pinned to first allowed CPU',
    'relink_timing_stats_enabled': True,
    'edit_versions_sha256': [hashlib.sha256(v).hexdigest() for v in versions],
    'inputs_sha256': {str(p): sha(p) for p in objects},
    'load_start': os.getloadavg(),
    'platform': subprocess.check_output(['uname', '-a'], text=True).strip(),
    'compiler': subprocess.check_output(['rustc', '--version'], text=True).strip(),
    'valgrind': subprocess.check_output(['valgrind', '--version'], text=True).strip(),
})

def save(): report_path.write_text(json.dumps(report, indent=2) + '\n')
def run(binary, argv, environment=env):
    ms, code, drained, diagnostic = bench_exec.run([str(binary), *argv], cwd=WORK, environment=environment)
    assert code == 0 and drained, diagnostic
    return ms, diagnostic

def count(arm, argv, name, environment=env):
    cpu = str(min(os.sched_getaffinity(0)))
    log = WORK / f'{name}-{arm}.cg'
    out = subprocess.run(['taskset', '-c', cpu, 'valgrind', '--tool=callgrind', '--fair-sched=yes', f'--callgrind-out-file={log}', str(BIN[arm]), *argv], cwd=WORK, env=environment, capture_output=True)
    assert out.returncode == 0, out.stderr.decode()
    return int(re.search(r'^summary: (\d+)', log.read_text(), re.M)[1])

if args.prepare:
    save(); print('Prepared 500 Mach-O objects', flush=True); sys.exit(0)

if args.instructions or args.timings:
    for name, argv in ({} if args.relinks_only else cases).items():
        output = WORK / 'cold.dylib'
        command = [*argv, '-o', str(output)]
        digests = set()
        for arm in BIN:
            bench_exec.remove_output(output); run(BIN[arm], command)
            digests.add(sha(output))
        assert len(digests) == 1, f'{name}: cold outputs differ'
        record = report['cold'].setdefault(name, {})
        record.update({'argv': command, 'identical_output': True, 'output_sha256': digests.pop()})
        if args.instructions:
            raw_counts = {arm: [] for arm in BIN}
            for repeat in range(args.instruction_repeats):
                for arm in (tuple(BIN) if repeat % 2 == 0 else tuple(reversed(BIN))):
                    bench_exec.remove_output(output)
                    raw_counts[arm].append(count(arm, command, name))
            counts = {arm: statistics.median(values) for arm, values in raw_counts.items()}
            record['instruction_samples'] = raw_counts
            record['instructions'] = counts
            record['candidate_instruction_delta_percent'] = 100 * (counts['cand'] / counts['base'] - 1)
            print(name, counts, record['candidate_instruction_delta_percent'], flush=True)
        if args.timings:
            rounds = 1000 if name.startswith('macho-one') else args.rounds
            samples = {arm: [] for arm in BIN}
            balanced = {arm: [] for arm in BIN}
            # Adjacent forward/reverse executions form an order-balanced round.
            for pair in range(rounds + 4):
                observations = {arm: [] for arm in BIN}
                for order in (tuple(BIN), tuple(reversed(BIN))):
                    for arm in order:
                        bench_exec.remove_output(output)
                        ms, _ = run(BIN[arm], command)
                        assert sha(output) == record['output_sha256']
                        observations[arm].append(ms)
                        if pair >= 4: samples[arm].append(ms)
                if pair >= 4:
                    for arm in BIN: balanced[arm].append(math.sqrt(math.prod(observations[arm])))
            record.update({'rounds': rounds, 'samples_ms': samples,
                'median_ms': {arm: statistics.median(values) for arm, values in samples.items()},
                'candidate_over_baseline': bench_stats.paired_ratio(balanced['base'], balanced['cand']),
                'candidate_over_previous': bench_stats.paired_ratio(balanced['prev'], balanced['cand'])})
            print(name, record['median_ms'], record['candidate_over_baseline'], flush=True)
        save()

    for scenario in ('plain', 'alias'):
        argv = common + ['--incremental', str(edit), f'@{rsp}']
        if scenario == 'alias': argv += ['-alias', '_value', '_alias']
        commands, environments = {}, {}
        record = report['relink'].setdefault(scenario, {'routes': {}})
        for arm in BIN:
            directory = WORK / arm / scenario
            directory.mkdir(exist_ok=True)
            output = directory / 'incremental.dylib'
            cache = directory / 'cache'
            for p in (output, cache, Path(str(cache) + '.macho-patch')):
                p.unlink(missing_ok=True)
            commands[arm] = [*argv, '-o', str(output)]
            environments[arm] = {**env, 'BALD_CACHE': str(cache)}
            edit.write_bytes(versions[0]); run(BIN[arm], commands[arm], environments[arm])
            edit.write_bytes(versions[1]); _, diagnostic = run(BIN[arm], [*commands[arm], '--stats'], environments[arm])
            route = 'patch' if 'patch-link' in diagnostic else 'full'
            record['routes'][arm] = route
            assert route == ('full' if scenario == 'alias' and arm == 'prev' else 'patch'), diagnostic
            symbols = subprocess.check_output(['llvm-nm', '-P', str(output)], text=True)
            value = re.search(r'^_value \S+ (\S+)', symbols, re.M)[1]
            if scenario == 'alias': assert re.search(r'^_alias \S+ (\S+)', symbols, re.M)[1] == value
        if args.instructions:
            raw_counts = {arm: [] for arm in BIN}
            for repeat in range(args.instruction_repeats):
                for arm in (tuple(BIN) if repeat % 2 == 0 else tuple(reversed(BIN))):
                    edit.write_bytes(versions[1]); run(BIN[arm], commands[arm], environments[arm])
                    edit.write_bytes(versions[0])
                    raw_counts[arm].append(count(arm, commands[arm], f'relink-{scenario}', environments[arm]))
            counts = {arm: statistics.median(values) for arm, values in raw_counts.items()}
            record['instruction_samples'] = raw_counts
            record['instructions'] = counts
            record['candidate_instruction_delta_percent'] = 100 * (counts['cand'] / counts['base'] - 1)
            print('relink-' + scenario, record, flush=True)
        if args.timings:
            # Instruction samples end on version A. Prime each arm with B so
            # the first timed A is an edit, including combined invocations.
            edit.write_bytes(versions[1])
            for arm in BIN:
                run(BIN[arm], commands[arm], environments[arm])
            samples = {arm: [] for arm in BIN}
            balanced = {arm: [] for arm in BIN}
            # Each arm sees both byte versions, so every execution changes its input.
            for pair in range(args.rounds + 4):
                observations = {arm: [] for arm in BIN}
                for version, order in enumerate((tuple(BIN), tuple(reversed(BIN)))):
                    for arm in order:
                        edit.write_bytes(versions[version])
                        ms, diagnostic = run(BIN[arm], [*commands[arm], '--stats'], environments[arm])
                        route = 'patch' if 'patch-link' in diagnostic else 'full'
                        assert route == record['routes'][arm], diagnostic
                        observations[arm].append(ms)
                        if pair >= 4: samples[arm].append(ms)
                if pair >= 4:
                    for arm in BIN: balanced[arm].append(math.sqrt(math.prod(observations[arm])))
            record.update({'rounds': args.rounds, 'samples_ms': samples,
                'median_ms': {arm: statistics.median(values) for arm, values in samples.items()},
                'candidate_over_baseline': bench_stats.paired_ratio(balanced['base'], balanced['cand']),
                'candidate_over_previous': bench_stats.paired_ratio(balanced['prev'], balanced['cand'])})
            print('relink-' + scenario, record['median_ms'], record['candidate_over_baseline'], flush=True)
        save()

if args.instructions or args.timings:
    rows = {**report['cold'], **{f'relink-{k}': v for k, v in report['relink'].items()}}
    deltas = {name: row['candidate_instruction_delta_percent'] for name, row in rows.items() if 'candidate_instruction_delta_percent' in row}
    report['instruction_gate'] = {'measured_rows': len(deltas), 'budget_percent': 1.5, 'passed': all(v <= 1.5 for v in deltas.values()), 'deltas_percent': deltas}
    if args.timings:
        for row in rows.values():
            low, high = row['candidate_over_baseline'][1:]
            row['wall_parity_within_one_percent'] = low >= .99 and high <= 1.01
        report['wall_gate'] = {'margin_percent': 1, 'passed': all(row['wall_parity_within_one_percent'] for row in rows.values()), 'ratio_interval': 'candidate/baseline geometric mean, two-sided 95% Student-t confidence interval'}
    report['load_end'] = os.getloadavg()
    save()
    assert not deltas or report['instruction_gate']['passed'], report['instruction_gate']
