#!/usr/bin/env python3
"""Matched release checks for Mach-O weak export roots on Linux.

Usage: reproduce.py BASELINE CANDIDATE --baseline-revision REV [--rounds 500]
Build both revisions with scripts/build-release.sh -p bald before measuring.
Fixtures cover ordinary links and duplicate public weak definitions. The latter
lose redundant code with dead stripping; visibility regressions have LLD oracles
in macho_layout_options.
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
work = Path('/tmp/bald-macho-weak-roots-perf')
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

def regular_fixture(item):
    machine, index = item
    directory = work / f'{machine}-regular'
    directory.mkdir(exist_ok=True)
    source = directory / f's{index}.c'
    obj = source.with_suffix('.o')
    if not obj.exists():
        source.write_text(f'int val{index} = {index};\n'
                          f'extern int val{(index + 1) % 300};\n'
                          f'int step{index}(void) {{ return val{index} + val{(index + 1) % 300}; }}\n')
        subprocess.run(['clang', f'--target={machine}-apple-macos11', '-O1',
                        '-fno-common', '-c', str(source), '-o', str(obj)], check=True)
    return obj

for machine in ['arm64', 'x86_64']:
    with ThreadPoolExecutor(max_workers=8) as pool:
        objects = list(pool.map(regular_fixture, [(machine, i) for i in range(300)]))
    rsp = work / f'{machine}-regular.rsp'
    rsp.write_text('\n'.join(str(p) for p in objects) + '\n')
    inputs[machine] = f'@{rsp}'
    tiny = work / f'tiny-{machine}.c'
    tiny.write_text('int value = 7; int answer(void){return value;}\n')
    subprocess.run(['clang', f'--target={machine}-apple-macos11', '-O1', '-c',
                    str(tiny), '-o', str(tiny.with_suffix('.o'))], check=True)
    for copy in range(2):
        source = work / f'{machine}-weak-{copy}.s'
        lines = ['.text']
        for i in range(300):
            value = i + 1 + copy * 1000
            body = f'mov w0, #{value}\nret' if machine == 'arm64' else f'movl ${value}, %eax\nretq'
            lines.append(f'.globl _weak{i}\n.weak_definition _weak{i}\n_weak{i}:\n{body}')
        lines.append('.subsections_via_symbols')
        source.write_text('\n'.join(lines) + '\n')
        subprocess.run(['clang', f'--target={machine}-apple-macos11', '-c', str(source),
                        '-o', str(source.with_suffix('.o'))], check=True)
cases = {}
for machine in ['arm64', 'x86_64']:
    tiny = str(work / f'tiny-{machine}.o')
    weak = [str(work / f'{machine}-weak-{i}.o') for i in range(2)]
    cases[f'{machine}-regular-one-dead-strip'] = ([tiny, '-dead_strip'], '1')
    cases[f'{machine}-regular-300-dead-strip'] = ([inputs[machine], '-dead_strip'], '1')
    cases[f'{machine}-regular-300-plain'] = ([inputs[machine]], '1')
    cases[f'{machine}-weak-300-dead-strip'] = ([*weak, '-dead_strip'], '1')
    cases[f'{machine}-weak-300-plain'] = (weak, '1')
cases['arm64-regular-300-dead-strip-four-workers'] = ([inputs['arm64'], '-dead_strip'], '4')
cases['arm64-weak-300-dead-strip-four-workers'] = ([str(work / f'arm64-weak-{i}.o') for i in range(2)] + ['-dead_strip'], '4')
if args.case:
    cases = {args.case: cases[args.case]}

record = {
    'scope': 'Linux cross-compiled Mach-O links, not native macOS timing; duplicate weak dead-strip outputs shrink',
    'baseline_revision': args.baseline_revision,
    'candidate_revision': subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip(),
    'candidate_diff_sha256': hashlib.sha256(subprocess.check_output(
        ['git', 'diff', args.baseline_revision, 'HEAD', '--', 'crates/bald-macho-live'], cwd=ROOT)).hexdigest(),
    'build_recipe': 'scripts/build-release.sh -p bald; same Rust toolchain and flags',
    'builds': {arm: {'path': str(path), 'sha256': sha(path)} for arm, path in bins.items()},
    'output_filesystem': subprocess.check_output(['stat', '-f', '-c', '%T', str(work)], text=True).strip(),
    'verification': 'Structural checks only on Linux; ordinary outputs are byte-identical, duplicate weak text shrinks to the selected definitions; integration tests compare exports and selected code with LLD',
    'regime': 'warm inputs, --no-fork, cache disabled, output removed before every link',
    'instruction_scheduler': 'Valgrind fair scheduling, one worker, first allowed CPU',
    'inputs_sha256': {str(p): sha(p) for p in [*work.glob('*.o'), *work.glob('*/*.o')]},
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

def text_size(path):
    data = path.read_bytes()
    u32 = lambda offset: int.from_bytes(data[offset:offset + 4], 'little')
    at = 32
    for _ in range(u32(16)):
        if u32(at) == 0x19:
            for index in range(u32(at + 64)):
                section = at + 72 + index * 80
                if data[section:section + 16].rstrip(b'\0') == b'__text':
                    return int.from_bytes(data[section + 40:section + 48], 'little')
        at += u32(at + 4)
    raise AssertionError('missing text section')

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
    digests = {}
    sizes = {}
    for arm in bins:
        link(arm, argv, env)
        digests[arm] = sha(output)
        sizes[arm] = text_size(output)
    changed_output = '-weak-' in name and '-dead-strip' in name
    if changed_output:
        expected = 300 * (8 if machine == 'arm64' else 6)
        assert sizes == {'base': 2 * expected, 'cand': expected}, sizes
    assert changed_output or len(set(digests.values())) == 1, f'{name}: output mismatch'
    row = record['cases'][name] = {'argv': argv, 'output_sha256': digests,
                                 'text_bytes': sizes, 'output_change': 'redundant weak code removed' if changed_output else 'byte-identical',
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
            assert sha(output) == row['output_sha256'][arm]
    row.update(timing_samples_ms=samples, pair_orders=orders,
               candidate_over_baseline_95ci=bench_stats.paired_ratio(samples['base'], samples['cand']))
    print(name, 'wall ratio and CI', row['candidate_over_baseline_95ci'], flush=True)
    save()
