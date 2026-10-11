#!/usr/bin/env python3
"""Focused Linux Mach-O checks; build both arms with build-release.sh -p bald.

Measures full links separately from warm null/patch links. Patch fixtures change
only one object's code, preserving imports, including mixed weak/strong users.
This is a local regression check, not a native macOS or canonical scorecard.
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
parser.add_argument('candidate', type=Path)
parser.add_argument('--baseline-revision', required=True)
parser.add_argument('--candidate-revision', help='Revision used to build the candidate; defaults to current HEAD')
parser.add_argument('--rounds', type=int, default=500)
parser.add_argument('--case', help='One case for an independent fixed-count follow-up')
parser.add_argument('--output', type=Path, default=Path(__file__).with_name('measurements.json'))
args = parser.parse_args()
work = Path('/tmp/bald-macho-import-strength-perf')
work.mkdir(exist_ok=True)
bins = {arm: work / arm / 'bald' for arm in ('base', 'cand')}
for arm, source in zip(bins, (args.baseline, args.candidate)):
    bins[arm].parent.mkdir(exist_ok=True)
    if source.resolve() != bins[arm].resolve():
        shutil.copy2(source, bins[arm])
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
env = bench_env.controlled_environment()
env.update(RAYON_NUM_THREADS='1')

def compile_object(source, output):
    subprocess.run(['clang', '--target=arm64-apple-macos11', '-O1', '-fno-common',
                    '-c', str(source), '-o', str(output)], check=True)

def regular_fixture(index):
    directory = work / 'regular'
    directory.mkdir(exist_ok=True)
    source = directory / f's{index}.c'
    obj = source.with_suffix('.o')
    if not obj.exists():
        source.write_text(f'int val{index} = {index};\n'
                          f'extern int val{(index + 1) % 300};\n'
                          f'int step{index}(void) {{ return val{index} + val{(index + 1) % 300}; }}\n')
        compile_object(source, obj)
    return obj

with ThreadPoolExecutor(max_workers=8) as pool:
    bulk = list(pool.map(regular_fixture, range(300)))
rsp = work / 'regular.rsp'
rsp.write_text('\n'.join(str(p) for p in bulk) + '\n')
tiny = work / 'tiny.c'
tiny.write_text('int value = 7; int answer(void){return value;}\n')
compile_object(tiny, tiny.with_suffix('.o'))
imports = 64
tbd = work / 'libSystem.tbd'
tbd.write_text('--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64-macos ]\n'
               'install-name: /usr/lib/libSystem.B.dylib\nexports:\n'
               '  - targets: [ arm64-macos ]\n    symbols: [ dyld_stub_binder, '
               + ', '.join(f'_imp{i}' for i in range(imports)) + ' ]\n...\n')
edit = work / 'edit.c'
versions = []
declarations = ''.join(f'extern int imp{i}(void);\n' for i in range(imports))
for value in range(2):
    edit.write_text(declarations + f'int edited(void){{return {value + 1} + '
                    + ' + '.join(f'imp{i}()' for i in range(imports)) + ';}\n')
    obj = work / f'version{value}.o'
    compile_object(edit, obj)
    versions.append(obj.read_bytes())
weak = work / 'weak.c'
weak.write_text(''.join(f'extern int imp{i}(void) __attribute__((weak_import));\n'
                       for i in range(imports))
                + 'int weak_probe(void){return '
                + ' + '.join(f'(imp{i} ? imp{i}() : 0)' for i in range(imports)) + ';}\n')
compile_object(weak, weak.with_suffix('.o'))
cases = {}
for size in ('tiny', '300'):
    regular = [str(tiny.with_suffix('.o'))] if size == 'tiny' else [f'@{rsp}']
    cases[f'cold-{size}'] = ('cold', regular, '1')
    for refs in ('strong', 'mixed'):
        fixture = [*regular, str(edit.with_suffix('.o')), str(tbd)]
        if refs == 'mixed':
            fixture.append(str(weak.with_suffix('.o')))
        for mode in ('initial', 'null', 'patch'):
            cases[f'{mode}-{refs}-{size}'] = (mode, fixture, '1')
cases['patch-mixed-300-four-workers'] = (*cases['patch-mixed-300'][:2], '4')
if args.case:
    cases = {args.case: cases[args.case]}
report = args.output.resolve()
raw_report = work / f'{report.stem}.raw.json'
record = {
    'scope': 'Linux cross-compiled arm64 Mach-O; local regression checks, not native macOS or canonical ranking',
    'baseline_revision': args.baseline_revision,
    'candidate_revision': args.candidate_revision or subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip(),
    'build_recipe': 'scripts/build-release.sh -p bald; same Rust toolchain and flags',
    'builds': {arm: {'path': str(path), 'sha256': sha(path)} for arm, path in bins.items()},
    'output_filesystem': subprocess.check_output(['stat', '-f', '-c', '%T', str(work)], text=True).strip(),
    'regime': 'warm inputs, --no-fork; cold links disable caches; initial links create fresh per-arm caches; null/patch links use initialized caches',
    'verification': 'Cold, initial and null outputs stable; patch outputs compared across arms after each identical edit history (patch allocation may evolve); every warm link must report its expected null/patch mode; native execution unavailable on Linux',
    'instruction_scheduler': 'Valgrind fair scheduling, one worker, first allowed CPU',
    'inputs_sha256': {str(p): sha(p) for p in [*bulk, tiny.with_suffix('.o'), weak.with_suffix('.o'), *work.glob('version*.o'), tbd]},
    'platform': subprocess.check_output(['uname', '-a'], text=True).strip(),
    'compiler': subprocess.check_output(['rustc', '--version'], text=True).strip(),
    'load_start': os.getloadavg(),
    'rounds_per_case': args.rounds,
    'cases': {},
}

def save():
    raw_report.write_text(json.dumps(record, indent=2) + '\n')
    compact = json.loads(json.dumps(record))
    compact['raw_report_sha256'] = sha(raw_report)
    inputs_manifest = compact.pop('inputs_sha256')
    compact['input_count'] = len(inputs_manifest)
    compact['input_manifest_sha256'] = hashlib.sha256(json.dumps(inputs_manifest, sort_keys=True).encode()).hexdigest()
    for row in compact['cases'].values():
        commands = row.pop('argv')
        row['argv_sha256'] = hashlib.sha256(json.dumps(commands).encode()).hexdigest()
        samples = row.pop('timing_samples_ms', None)
        if samples:
            row['wall_ms_geometric_mean'] = {arm: statistics.geometric_mean(values) for arm, values in samples.items()}
        orders = row.pop('pair_orders', None)
        if orders:
            row['pair_order_counts'] = {order: orders.count(order) for order in set(orders)}
    report.write_text(json.dumps(compact, indent=2) + '\n')

def commands(name, mode, fixture):
    result = {}
    for arm in bins:
        directory = work / arm / name
        directory.mkdir(exist_ok=True)
        output = directory / 'output.dylib'
        arguments = ['--no-fork', '--stats', '-dylib', '-install_name', '/usr/local/lib/output.dylib', '-arch', 'arm64',
                     '-platform_version', 'macos', '14', '14', '-o', str(output), *fixture]
        if mode != 'cold':
            arguments.insert(0, '--incremental')
        result[arm] = [str(bins[arm]), *arguments]
    return result

def environment(name, arm, mode, workers='1'):
    return dict(env, RAYON_NUM_THREADS=workers,
                BALD_CACHE='0' if mode == 'cold' else str(work / arm / name / 'cache'))

def output_path(name, arm):
    return work / arm / name / 'output.dylib'

def validate_mode(mode, diagnostic):
    if mode in ('null', 'patch'):
        assert f'{mode}-link' in diagnostic, diagnostic
    else:
        assert 'null-link' not in diagnostic and 'patch-link:' not in diagnostic, diagnostic

def prepare_output(name, arm, mode):
    if mode in ('cold', 'initial'):
        bench_exec.remove_output(output_path(name, arm))
    if mode == 'initial':
        for path in (work / arm / name).glob('cache*'):
            path.unlink()

def run(name, arm, mode, argv, workers='1'):
    prepare_output(name, arm, mode)
    ms, code, drained, diagnostic = bench_exec.run(argv, cwd=work, environment=environment(name, arm, mode, workers))
    assert code == 0 and drained, diagnostic
    validate_mode(mode, diagnostic)
    return ms

def initialize(name, mode, argv):
    edit.with_suffix('.o').write_bytes(versions[0])
    if mode in ('null', 'patch'):
        for arm in bins:
            directory = work / arm / name
            for path in directory.glob('cache*'):
                path.unlink()
            bench_exec.remove_output(output_path(name, arm))
            result = subprocess.run(argv[arm], cwd=work, env=environment(name, arm, mode), capture_output=True, text=True)
            assert result.returncode == 0, result.stderr
            validate_mode('initial', result.stderr)

# Complete profiling and correctness checks before wall timings.
for name, (mode, fixture, workers) in cases.items():
    argv = commands(name, mode, fixture)
    initialize(name, mode, argv)
    row = record['cases'][name] = {'argv': argv, 'mode': mode, 'timing_workers': workers,
                                  'instruction_samples': {arm: [] for arm in bins}, 'output_sha256_by_version': {}}
    for version in (1, 0) if mode == 'patch' else (0,):
        edit.with_suffix('.o').write_bytes(versions[version])
        digests = {}
        for arm in bins:
            run(name, arm, mode, argv[arm])
            digests[arm] = sha(output_path(name, arm))
        assert len(set(digests.values())) == 1, (name, digests)
        row['output_sha256_by_version'][str(version)] = digests['base']
    for repeat in range(3):
        initialize(name, mode, argv)
        if mode == 'patch':
            edit.with_suffix('.o').write_bytes(versions[1])
        for arm in (tuple(bins) if repeat % 2 == 0 else tuple(reversed(bins))):
            prepare_output(name, arm, mode)
            log = work / f'{name}-{arm}.cg'
            result = subprocess.run(['taskset', '-c', str(min(os.sched_getaffinity(0))),
                'valgrind', '--tool=callgrind', '--fair-sched=yes', f'--callgrind-out-file={log}', *argv[arm]],
                cwd=work, env=environment(name, arm, mode), capture_output=True, text=True)
            assert result.returncode == 0, result.stderr
            validate_mode(mode, result.stderr)
            row['instruction_samples'][arm].append(int(re.search(r'^summary: (\d+)', log.read_text(), re.M)[1]))
    counts = {arm: statistics.median(samples) for arm, samples in row['instruction_samples'].items()}
    row['instruction_delta_percent'] = 100 * (counts['cand'] / counts['base'] - 1)
    print(name, 'instructions', row['instruction_delta_percent'], flush=True)
    save()

for name, row in record['cases'].items():
    mode, argv = row['mode'], row['argv']
    initialize(name, mode, argv)
    orders = bench_stats.balanced_pair_orders(args.rounds, name)
    samples = {arm: [] for arm in bins}
    for index in range(10 + args.rounds):
        version = (index + 1) % 2 if mode == 'patch' else 0
        if mode == 'patch':
            edit.with_suffix('.o').write_bytes(versions[version])
        digests = {}
        for letter in 'AB' if index < 10 else orders[index - 10]:
            arm = 'base' if letter == 'A' else 'cand'
            ms = run(name, arm, mode, argv[arm], row['timing_workers'])
            digests[arm] = sha(output_path(name, arm))
            if mode != 'patch':
                assert digests[arm] == row['output_sha256_by_version'][str(version)], name
            if index >= 10:
                samples[arm].append(ms)
        assert len(set(digests.values())) == 1, (name, index, digests)
    logs = bench_stats.paired_log_ratios(samples['base'], samples['cand'])
    error = statistics.stdev(logs) / math.sqrt(len(logs))
    p = bench_stats.t_cdf((statistics.mean(logs) - math.log(1.01)) / error, len(logs) - 1) if error else float(statistics.mean(logs) >= math.log(1.01))
    row.update(timing_samples_ms=samples, pair_orders=orders,
               candidate_over_baseline_95ci=bench_stats.paired_ratio(samples['base'], samples['cand']),
               noninferiority_p_1_percent=p)
    print(name, 'wall ratio and CI', row['candidate_over_baseline_95ci'], flush=True)
    save()
names = list(record['cases'])
decisions = bench_stats.holm([record['cases'][name]['noninferiority_p_1_percent'] for name in names], alpha=0.025)
record['noninferiority'] = {'margin_percent': 1, 'suite_alpha': 0.025,
                          'cleared': [name for name, clear in zip(names, decisions) if clear],
                          'inconclusive': [name for name, clear in zip(names, decisions) if not clear],
                          'follow_up': 'Any follow-up uses fresh fixed-count samples and suite alpha 0.025; no pooling or early stopping'}
record['load_end'] = os.getloadavg()
save()
