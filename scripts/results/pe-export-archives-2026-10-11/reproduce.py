#!/usr/bin/env python3
"""Matched release checks for decorated PE archive exports on Linux.

Usage: reproduce.py BASELINE CANDIDATE --baseline-revision REV [--rounds 500]
Build both revisions with scripts/build-release.sh -p bald before measuring.
Fixtures cover unchanged valid outputs. Previously broken decorated archive exports and later
default-library discovery are covered by pe_exports integration tests.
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
work = Path('/tmp/bald-export-archives-perf')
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
    obj = source.with_suffix('.obj')
    if not obj.exists():
        initializer = '' if common else f' = {index}'
        source.write_text(f'int val{index}{initializer};\n'
                          f'extern int val{(index + 1) % 300};\n'
                          f'int step{index}(void) {{ return val{index} + val{(index + 1) % 300}; }}\n')
        subprocess.run(['clang', f'--target={machine}-w64-windows-gnu',
                        '-O1', '-fcommon' if common else '-fno-common',
                        '-c', str(source), '-o', str(obj)], check=True)
    return obj

with ThreadPoolExecutor(max_workers=8) as pool:
    for machine, common in [('x86_64', False), ('i686', False), ('x86_64', True)]:
        objects = list(pool.map(fixture, [(machine, i, common) for i in range(300)]))
        rsp = work / f'{machine}-{common}.rsp'
        rsp.write_text('\n'.join(str(p) for p in objects) + '\n')
        inputs[machine, common] = f'@{rsp}'
tiny = work / 'tiny.c'
tiny.write_text('int value = 7; int answer(void) { return value; }\n')
for machine in ['x86_64', 'i686']:
    subprocess.run(['clang', f'--target={machine}-w64-windows-gnu', '-O1',
                    '-c', str(tiny), '-o', str(work / f'tiny-{machine}.obj')], check=True)
cases = {
    'x64-auto-one': (['--export-all-symbols', str(work / 'tiny-x86_64.obj')], '1'),
    'i386-auto-one': (['--export-all-symbols', str(work / 'tiny-i686.obj')], '1'),
    'x64-auto-300': (['--export-all-symbols', inputs['x86_64', False]], '1'),
    'x64-auto-300-four-workers': (['--export-all-symbols', inputs['x86_64', False]], '4'),
    'x64-explicit-300': (['/EXPORT:step0', inputs['x86_64', False]], '1'),
    'i386-explicit-300': (['/EXPORT:step0', inputs['i686', False]], '1'),
    'x64-explicit-common-300': (['/EXPORT:val0,DATA', inputs['x86_64', True]], '1'),
}
comdat = work / 'comdat'
comdat.mkdir(exist_ok=True)
for index in range(300):
    source = comdat / f's{index}.c'
    obj = source.with_suffix('.obj')
    if not obj.exists():
        source.write_text(f'int step{index}(void) {{ return {index}; }}\n')
        subprocess.run(['clang', '--target=x86_64-w64-windows-gnu', '-O1',
                        '-ffunction-sections', '-faddrsig', '-c', str(source), '-o', str(obj)], check=True)
rsp = work / 'comdat.rsp'
rsp.write_text('\n'.join(str(comdat / f's{i}.obj') for i in range(300)) + '\n')
cases.update({
    'x64-comdat-300-gc': (['/EXPORT:step0', '--gc-sections', f'@{rsp}'], '1'),
    'x64-comdat-300-safe-icf': (['/EXPORT:step0', '--icf=safe', f'@{rsp}'], '1'),
    'x64-comdat-300-gc-safe-icf': (['/EXPORT:step0', '--gc-sections', '--icf=safe', f'@{rsp}'], '1'),
})
# Include both already defined exports and ordinary archive extraction. The
# i386 archive uses exact decorated targets: undecorated targets previously
# failed, so their correctness is checked separately from valid-output timings.
for machine in ['x86_64', 'i686']:
    source = work / f'unused-{machine}.c'
    source.write_text('int unavailable(void); int unused(void){ return unavailable(); }\n')
    obj = source.with_suffix('.obj')
    subprocess.run(['clang', f'--target={machine}-w64-windows-gnu', '-O1',
                    '-c', str(source), '-o', str(obj)], check=True)
    unused = work / f'unused-{machine}.lib'
    subprocess.run(['llvm-ar', 'rcs', str(unused), str(obj)], check=True)
    archive = work / f'all-{machine}.lib'
    members = [str(work / f'{machine}-False' / f's{i}.obj') for i in range(300)]
    subprocess.run(['llvm-ar', 'rcs', str(archive), *members], check=True)
    tag = 'x64' if machine == 'x86_64' else 'i386'
    many = [f'/EXPORT:step{i}' for i in range(300)]
    cases[f'msvc-{tag}-300-exports-unused-archive'] = (
        [*many, inputs[machine, False], str(unused)], '1')
    archive_exports = [f'/EXPORT:step{i}=' + ('_' if machine == 'i686' else '') + f'step{i}'
                       for i in range(300)]
    cases[f'{tag}-300-exports-archive'] = ([*archive_exports, str(archive)], '1')

if args.case:
    cases = {args.case: cases[args.case]}

record = {
    'scope': 'Linux cross-compiled PE cold links; unchanged valid outputs, not native Windows timing',
    'baseline_revision': args.baseline_revision,
    'candidate_revision': subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip(),
    'candidate_diff_sha256': hashlib.sha256(subprocess.check_output(
        ['git', 'diff', args.baseline_revision, 'HEAD', '--', 'crates/bald-pe-driver-extract', 'crates/bald-pe-driver-load',
         'crates/bald-pe-extract-load', 'crates/bald-pe-extract-traverse', 'crates/bald-pe-extract-types'], cwd=ROOT)).hexdigest(),
    'build_recipe': 'scripts/build-release.sh -p bald; same Rust toolchain and flags',
    'builds': {arm: {'path': str(path), 'sha256': sha(path)} for arm, path in bins.items()},
    'regime': 'warm inputs, --no-fork, cache disabled, output removed before every link',
    'instruction_scheduler': 'Valgrind fair scheduling, one worker, first allowed CPU',
    'inputs_sha256': {str(p): sha(p) for p in [*work.glob('*/*.obj'), *work.glob('tiny-*.obj')]},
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
output = work / 'output.dll'

def link(arm, argv, environment):
    bench_exec.remove_output(output)
    ms, code, drained, diagnostic = bench_exec.run(
        [str(bins[arm]), *argv], cwd=work, environment=environment)
    assert code == 0 and drained, diagnostic
    return ms

# Finish all profiling before starting wall timings.
for name, (arguments, workers) in cases.items():
    prefix = ['--no-fork', '/DLL', '/NOENTRY', f'/OUT:{output}'] if name.startswith('msvc-') else [
        '--no-fork', '--dll', '-o', str(output)]
    argv = [*prefix, *arguments]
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
