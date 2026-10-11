#!/usr/bin/env python3
"""Matched release checks for PE image-base alias resolution on Linux.

Usage: reproduce.py BASELINE CANDIDATE --baseline-revision REV [--rounds 500]
Build both revisions with scripts/build-release.sh -p bald before measuring.
Fixtures cover unchanged valid outputs. Previously failing image-base aliases and /INCLUDE
roots are covered by the pe symbol integration tests and LLD oracles.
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
work = Path('/tmp/bald-pe-image-base-alias-perf')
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
absolute_source = work / 'absolute.s'
absolute_source.write_text('.globl unrelated_absolute\nunrelated_absolute = 17\n')
absolute = absolute_source.with_suffix('.obj')
subprocess.run(['clang', '--target=x86_64-w64-windows-gnu', '-c', str(absolute_source), '-o', str(absolute)], check=True)
weak_source = work / 'weak.s'
weak_source.write_text('\n'.join(f'.weak weak{i}\n.set weak{i}, step{i}' for i in range(300)) + '\n')
weak = weak_source.with_suffix('.obj')
subprocess.run(['clang', '--target=x86_64-w64-windows-gnu', '-c', str(weak_source), '-o', str(weak)], check=True)
aliases = [f'/alternatename:alias{i}=step{i}' for i in range(300)]
direct_base_source = work / 'direct-base.s'
direct_base_source.write_text('.data\n.quad __ImageBase\n')
direct_base = direct_base_source.with_suffix('.obj')
subprocess.run(['clang', '--target=x86_64-w64-windows-gnu', '-c', str(direct_base_source), '-o', str(direct_base)], check=True)
cases = {
    'x64-auto-one': (['--export-all-symbols', str(work / 'tiny-x86_64.obj')], '1'),
    'i386-auto-one': (['--export-all-symbols', str(work / 'tiny-i686.obj')], '1'),
    'x64-auto-300': (['--export-all-symbols', inputs['x86_64', False]], '1'),
    'i386-auto-300': (['--export-all-symbols', inputs['i686', False]], '1'),
    'x64-common-300': (['--export-all-symbols', inputs['x86_64', True]], '1'),
    'msvc-alias-one': (['/export:answer', '/alternatename:alias=answer', str(work / 'tiny-x86_64.obj')], '1'),
    'msvc-aliases-300': (['/export:step0', *aliases, inputs['x86_64', False]], '1'),
    'msvc-absolute-one': (['/export:answer', str(absolute), str(work / 'tiny-x86_64.obj')], '1'),
    'msvc-absolute-aliases-300': (['/export:step0', str(absolute), *aliases, inputs['x86_64', False]], '1'),
    'msvc-absolute-weak-300': (['/export:step0', str(absolute), str(weak), inputs['x86_64', False]], '1'),
    'msvc-direct-header-one': (['/export:answer', str(direct_base), str(work / 'tiny-x86_64.obj')], '1'),
    'msvc-incremental-header-one': (['/incremental', '/export:answer', str(direct_base), str(work / 'tiny-x86_64.obj')], '1'),
    'msvc-incremental-aliases-300': (['/incremental', '/export:step0', *aliases, inputs['x86_64', False]], '1'),
    'msvc-weak-300': (['/export:step0', str(weak), inputs['x86_64', False]], '1'),
    'msvc-absolute-aliases-300-four-workers': (['/export:step0', str(absolute), *aliases, inputs['x86_64', False]], '4'),
}

if args.case:
    cases = {args.case: cases[args.case]}

record = {
    'scope': 'Linux cross-compiled PE cold links; unchanged valid outputs, not native Windows timing',
    'baseline_revision': args.baseline_revision,
    'candidate_revision': subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip(),
    'candidate_diff_sha256': hashlib.sha256(subprocess.check_output(
        ['git', 'diff', args.baseline_revision, 'HEAD', '--', 'crates/bald-pe-image-layout', 'crates/bald-pe-write-reloc',
         'crates/bald-pe-incr-record', 'crates/bald-pe-incr'], cwd=ROOT)).hexdigest(),
    'build_recipe': 'scripts/build-release.sh -p bald; same Rust toolchain and flags',
    'builds': {arm: {'path': str(path), 'sha256': sha(path)} for arm, path in bins.items()},
    'output_filesystem': subprocess.check_output(['findmnt', '-n', '-o', 'FSTYPE', '-T', str(work)], text=True).strip(),
    'verification': 'Byte-identical PE images; runtime behavior covered by integration tests under Wine; local performance measurements, not native Windows timing or canonical scorecard',
    'regime': 'warm inputs, --no-fork, cache disabled, output removed before every link',
    'instruction_scheduler': 'Valgrind fair scheduling, one worker, first allowed CPU',
    'inputs_sha256': {str(p): sha(p) for p in [*work.glob('*/*.obj'), *work.glob('*.obj')]},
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
