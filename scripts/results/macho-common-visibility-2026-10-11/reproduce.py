#!/usr/bin/env python3
"""Matched release checks for Mach-O common visibility on Linux.

Usage: reproduce.py BASELINE CANDIDATE --baseline-revision REV [--rounds 500]
Build both revisions with scripts/build-release.sh -p bald before measuring.
Fixtures cover unchanged valid outputs. Hidden commons, export-list visibility,
aliases and hidden archives are covered by macho_core integration tests.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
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
parser.add_argument('candidate', type=Path)
parser.add_argument('--baseline-revision', required=True)
parser.add_argument('--rounds', type=int, default=500)
parser.add_argument('--case', help='Run one named case for an independent fixed-count follow-up')
parser.add_argument('--output', type=Path, default=Path(__file__).with_name('measurements.json'))
args = parser.parse_args()
work = Path('/tmp/bald-macho-common-perf')
work.mkdir(exist_ok=True)
bins = {arm: work / arm / 'bald' for arm in ('base', 'cand')}
for arm, source in zip(bins, (args.baseline, args.candidate)):
    bins[arm].parent.mkdir(exist_ok=True)
    if source.resolve() != bins[arm].resolve():
        shutil.copy2(source, bins[arm])
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
env = bench_env.controlled_environment()
env.update(BALD_CACHE='0', RAYON_NUM_THREADS='1')
inputs = {}

def fixture(item):
    machine, index, common = item
    directory = work / f'{machine}-{common}'
    directory.mkdir(exist_ok=True)
    source = directory / f's{index}.c'
    obj = source.with_suffix('.o')
    if not obj.exists():
        initializer = '' if common else f' = {index}'
        shared = 'int shared;\n' if common else ''
        source.write_text(shared + f'int val{index}{initializer};\n'
                          f'extern int val{(index + 1) % 300};\n'
                          f'int step{index}(void) {{ return val{index} + val{(index + 1) % 300}; }}\n')
        subprocess.run(['clang', f'--target={machine}-apple-macos11',
                        '-O1', '-fcommon' if common else '-fno-common',
                        '-c', str(source), '-o', str(obj)], check=True)
    return obj

with ThreadPoolExecutor(max_workers=8) as pool:
    for machine in ['arm64', 'x86_64']:
        for common in [False, True]:
            objects = list(pool.map(fixture, [(machine, i, common) for i in range(300)]))
            rsp = work / f'{machine}-{common}.rsp'
            rsp.write_text('\n'.join(str(p) for p in objects) + '\n')
            inputs[machine, common] = f'@{rsp}'
for machine in ['arm64', 'x86_64']:
    for common in [False, True]:
        source = work / f'tiny-{machine}-{common}.c'
        source.write_text('int value' + (';' if common else ' = 7;') + ' int answer(void){return value;}\n')
        subprocess.run(['clang', f'--target={machine}-apple-macos11', '-O1',
                        '-fcommon' if common else '-fno-common', '-c', str(source),
                        '-o', str(source.with_suffix('.o'))], check=True)
cases = {}
for machine in ['arm64', 'x86_64']:
    for common in [False, True]:
        tag = 'common' if common else 'regular'
        cases[f'{machine}-{tag}-one'] = ([str(work / f'tiny-{machine}-{common}.o')], '1')
        cases[f'{machine}-{tag}-300'] = ([inputs[machine, common]], '1')
cases['arm64-common-300-four-workers'] = ([inputs['arm64', True]], '4')
cases['arm64-common-300-alias'] = ([inputs['arm64', True], '-alias', '_val0', '_alias'], '1')
cases['x86_64-common-300-dead-strip'] = ([inputs['x86_64', True], '-dead_strip'], '1')
cases['arm64-common-300-static'] = ([inputs['arm64', True], '-static', '-e', '_step0'], '1')
if args.case:
    cases = {args.case: cases[args.case]}

record = {
    'scope': 'Linux cross-compiled Mach-O cold links; unchanged valid outputs, not native macOS timing',
    'baseline_revision': args.baseline_revision,
    'candidate_revision': subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip(),
    'candidate_diff_sha256': hashlib.sha256(subprocess.check_output(
        ['git', 'diff', args.baseline_revision, 'HEAD', '--', 'crates/bald-macho-link-synthetics', 'crates/bald-macho-prepare', 'crates/bald-macho-driver',
         'crates/bald-macho-exports', 'crates/bald-macho-write', 'crates/bald-macho-link-image'], cwd=ROOT)).hexdigest(),
    'build_recipe': 'scripts/build-release.sh -p bald; same Rust toolchain and flags',
    'builds': {arm: {'path': str(path), 'sha256': sha(path)} for arm, path in bins.items()},
    'regime': 'warm inputs, --no-fork, cache disabled, output removed before every link',
    'instruction_scheduler': 'Valgrind fair scheduling, one worker, first allowed CPU',
    'inputs_sha256': {str(p): sha(p) for p in [*work.glob('*/*.o'), *work.glob('tiny-*.o')]},
    'platform': subprocess.check_output(['uname', '-a'], text=True).strip(),
    'compiler': subprocess.check_output(['rustc', '--version'], text=True).strip(),
    'load_start': os.getloadavg(),
    'cases': {},
}
report = args.output.resolve()
raw_report = work / f'{report.stem}.raw.json'

def save():
    raw_report.write_text(json.dumps(record, indent=2) + '\n')
    compact = json.loads(json.dumps(record))
    compact['raw_report_sha256'] = sha(raw_report)
    compact['rounds_per_case'] = args.rounds
    inputs = compact.pop('inputs_sha256')
    compact['input_count'] = len(inputs)
    compact['input_manifest_sha256'] = hashlib.sha256(
        json.dumps(inputs, sort_keys=True).encode()).hexdigest()
    for row in compact['cases'].values():
        argv = row.pop('argv')
        row['argument_count'] = len(argv)
        row['argv_sha256'] = hashlib.sha256(json.dumps(argv).encode()).hexdigest()
        samples = row.pop('timing_samples_ms', None)
        if samples:
            row['wall_ms_geometric_mean'] = {arm: statistics.geometric_mean(values)
                                             for arm, values in samples.items()}
        orders = row.pop('pair_orders', None)
        if orders:
            row['pair_order_counts'] = {order: orders.count(order) for order in set(orders)}
    report.write_text(json.dumps(compact, indent=2) + '\n')
output = work / 'output.dylib'

def link(arm, argv, environment):
    bench_exec.remove_output(output)
    ms, code, drained, diagnostic = bench_exec.run(
        [str(bins[arm]), *argv], cwd=work, environment=environment)
    assert code == 0 and drained, diagnostic
    return ms

# Finish all profiling before starting wall timings.
for name, (arguments, workers) in cases.items():
    machine = 'x86_64' if name.startswith('x86_64') else 'arm64'
    kind = [] if name.endswith('-static') else ['-dylib']
    argv = ['--no-fork', '-arch', machine, '-platform_version', 'macos', '11.0', '11.0',
            '-o', str(output), *kind, *arguments]
    digests = set()
    for arm in bins:
        link(arm, argv, env)
        digests.add(sha(output))
    assert len(digests) == 1, f'{name}: output mismatch'
    row = record['cases'][name] = {'argv': argv, 'identical_output_sha256': digests.pop(),
                                 'timing_workers': workers, 'instruction_samples': {arm: [] for arm in bins}}
    for repeat in range(3):
        for arm in (tuple(bins) if repeat % 2 == 0 else tuple(reversed(bins))):
            bench_exec.remove_output(output)
            log = work / f'{name}-{arm}.cg'
            subprocess.run(['taskset', '-c', str(min(os.sched_getaffinity(0))),
                'valgrind', '--tool=callgrind', '--fair-sched=yes',
                f'--callgrind-out-file={log}', str(bins[arm]), *argv],
                cwd=work, env=env, check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            row['instruction_samples'][arm].append(int(re.search(r'^summary: (\d+)', log.read_text(), re.M)[1]))
    counts = {arm: statistics.median(samples) for arm, samples in row['instruction_samples'].items()}
    row['instruction_delta_percent'] = 100 * (counts['cand'] / counts['base'] - 1)
    print(name, 'instructions', row['instruction_delta_percent'], flush=True)
    save()

for name, row in record['cases'].items():
    timing_env = dict(env, RAYON_NUM_THREADS=row['timing_workers'])
    orders = bench_stats.balanced_pair_orders(args.rounds, name)
    samples = {arm: [] for arm in bins}
    for _ in range(10):
        for arm in bins:
            link(arm, row['argv'], timing_env)
    for order in orders:
        for letter in order:
            arm = 'base' if letter == 'A' else 'cand'
            samples[arm].append(link(arm, row['argv'], timing_env))
            assert sha(output) == row['identical_output_sha256']
    row.update(timing_samples_ms=samples, pair_orders=orders,
               candidate_over_baseline_95ci=bench_stats.paired_ratio(samples['base'], samples['cand']))
    print(name, 'wall ratio and CI', row['candidate_over_baseline_95ci'], flush=True)
    save()
